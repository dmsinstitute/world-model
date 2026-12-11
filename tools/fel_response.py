"""Strict two-way FEL dialogue validator with deterministic ambiguity diagnostics.

Enforces that BOTH user messages and assistant replies consist strictly of valid
FEL sentences against a world model (without adopting statements). When a
message fails validation, explains both the exact FEL compiler error and what
is ambiguous, vague, undefined, or underspecified so the speaker can rewrite it
in unambiguous FEL.

Protocol: one JSON request on stdin:
  {
    "worldModelPath": "...",
    "operation": "context" | "user" | "assistant" | "response" | "turn",
    "text": "...",                  # for user / assistant / response
    "userText": "...",              # for turn
    "assistantText": "..."          # for turn
  }
One JSON result on stdout:
  {
    "ok": bool,
    "role": "user" | "assistant" | "turn" | "context",
    "errors": [...],
    "ambiguities": [...],
    "feedback": "...",              # concise human-readable rejection summary
    "examples": [...]
  }
"""
from __future__ import annotations

import json
import re
import sys

from fel import FLError, input_examples
from wmfs import Checker

_PRONOUNS = {
    'it', 'its', 'this', 'that', 'these', 'those',
    'they', 'them', 'their', 'theirs',
    'he', 'him', 'his', 'she', 'her', 'hers',
    'something', 'anything', 'someone', 'anyone', 'stuff', 'thing', 'things',
}

_VAGUE_WORDS = {
    'usually', 'often', 'sometimes', 'mostly', 'generally', 'typically',
    'roughly', 'approximately', 'about', 'around', 'nearly', 'almost',
    'maybe', 'perhaps', 'probably', 'possibly', 'likely', 'unlikely',
    'soon', 'quickly', 'slowly', 'fast', 'slow', 'big', 'small', 'large',
    'good', 'bad', 'better', 'worse', 'best', 'worst', 'nice', 'fine',
    'properly', 'correctly', 'reasonable', 'reasonably', 'appropriate',
    'adequate', 'sufficient', 'enough', 'too', 'very', 'quite', 'fairly',
    'somehow', 'etc', 'should', 'might', 'could', 'would', 'maybe',
}

_PROSE_LEADERS = re.compile(
    r'^(?:sure|yes|no|ok|okay|hi|hello|hey|thanks|thank you|please|well|actually|'
    r'basically|i think|i believe|in my opinion|note that|here is|let me)\b',
    re.IGNORECASE,
)

_INFIX_HINTS = [
    ('>=', 'use "is at least" instead of ">="'),
    ('<=', 'use "is at most" instead of "<="'),
    ('==', 'use "is" instead of "=="'),
    ('!=', 'use "is not" instead of "!="'),
    ('>', 'use "is greater than" instead of ">"'),
    ('<', 'use "is less than" instead of "<"'),
    ('+', 'use "the sum of X and Y" instead of "+"'),
]

_WORD_RE = re.compile(r"[A-Za-z][A-Za-z0-9_']*")


def sentences(text):
    """The FEL sentences of a message: one per nonempty line, or a JSON array of strings. None if neither."""
    if not isinstance(text, str):
        return None
    stripped = text.strip()
    if stripped.startswith('['):
        try:
            found = json.loads(stripped)
        except ValueError:
            return None
    else:
        found = [line.strip() for line in stripped.splitlines() if line.strip()]
    if not isinstance(found, list) or not 1 <= len(found) <= 100 or any(not isinstance(s, str) or not s.strip() for s in found):
        return None
    return [s.strip() for s in found]


def _known_vocab(env) -> set[str]:
    known: set[str] = set()
    for attr in ('kinds', 'objects', 'functions', 'predicates', 'units', 'constants'):
        bag = getattr(env, attr, None)
        if isinstance(bag, dict):
            for key in bag:
                known.add(str(key).lower())
        elif isinstance(bag, (set, list, tuple)):
            for key in bag:
                known.add(str(key).lower())
    return known


def diagnose_ambiguity(statement: str, error: dict, env) -> list[dict]:
    """Identify specific ambiguities, vague terms, or missing formal structure in a failed statement."""
    issues: list[dict] = []
    seen: set[tuple[str, str]] = set()
    known = _known_vocab(env)

    def add(kind: str, token: str, reason: str, suggestion: str) -> None:
        key = (kind, token.lower())
        if key not in seen:
            seen.add(key)
            issues.append({
                'kind': kind,
                'token': token,
                'reason': reason,
                'suggestion': suggestion,
            })

    s = statement.strip()
    words = _WORD_RE.findall(s)
    lower_words = [w.lower() for w in words]

    # 1. Questions or conversational prose / markdown
    if s.endswith('?'):
        add(
            'prose_question',
            '?',
            'Questions are not FEL statements.',
            'State a declarative FEL claim, definition, or hypothesis ending with ".".',
        )
    if _PROSE_LEADERS.search(s):
        m = _PROSE_LEADERS.search(s)
        add(
            'conversational_prose',
            m.group(0),
            f'Conversational prose ("{m.group(0)}") is not allowed in strict FEL mode.',
            'Write only bare FEL sentences, one per line, with no greetings or commentary.',
        )
    if re.search(r'(^#{1,6}\s|```|\*\*|^[-*]\s)', s):
        add(
            'markdown_formatting',
            s[:16],
            'Markdown formatting (headings, bullets, code fences, bold) is not valid FEL.',
            'Output plain FEL sentences only, one per line.',
        )

    # 2. Ungrounded pronouns / demonstratives
    for w in words:
        lw = w.lower()
        if lw in _PRONOUNS and lw not in known:
            add(
                'ungrounded_reference',
                w,
                f'Ambiguous reference "{w}": FEL does not allow unbound pronouns or demonstratives.',
                'Name the concrete entity (e.g. "battery_1") or bind a typed variable (e.g. "Every vault V, ...").',
            )

    # 3. Vague hedges / subjective modifiers not defined in the world model
    for w in words:
        lw = w.lower()
        if lw in _VAGUE_WORDS and lw not in known:
            add(
                'vague_term',
                w,
                f'Ambiguous/unbounded word "{w}" has no formal meaning in this world model.',
                'Replace with an explicit numeric bound, quantifier ("every"/"some"), or a defined predicate.',
            )

    # 4. Missing quantifier on conditional / general rule
    if re.match(r'^if\b', s, re.IGNORECASE) and not re.search(r'\b(every|some)\b', s, re.IGNORECASE):
        add(
            'missing_quantifier',
            'if',
            'Conditional rule has no explicit scope/quantifier (unclear which entities or variables it binds).',
            'Prefix with explicit quantifiers, e.g. "Every <kind> X, if ... then ...".',
        )

    # 5. Infix math/comparison operators or missing period
    masked = s
    for sym, hint in _INFIX_HINTS:
        if sym in masked:
            add(
                'non_fel_operator',
                sym,
                f'Symbolic operator "{sym}" is not valid FEL syntax.',
                hint,
            )
            masked = masked.replace(sym, ' ')
    if s and not s.endswith('.') and not s.endswith('?'):
        add(
            'missing_period',
            s[-10:],
            'FEL statements must end with a period (".").',
            'Add a trailing "." to terminate the FEL statement.',
        )

    # 6. Undefined word / type or unit mismatch from the FEL parser error itself
    msg = str(error.get('reason') or error.get('message') or error.get('error') or '')
    word_field = error.get('word')
    if word_field and isinstance(word_field, str) and word_field.strip():
        term = word_field.strip()
        add(
            'undefined_term',
            term,
            f'Undefined or misused term "{term}": {msg}',
            f'Define "{term}" first (e.g. "A {term} is a kind of object.") or use an existing world-model term.',
        )
    else:
        m_undef = re.search(r"['\"]([^'\"]+)['\"].*(?:not defined|has no definition|unknown|undefined)", msg, re.IGNORECASE)
        if not m_undef:
            m_undef = re.search(r"(?:unknown|undefined)\s+(?:word|kind|term|name|predicate|unit)?\s*['\"]?([A-Za-z0-9_ -]+)['\"]?", msg, re.IGNORECASE)
        if m_undef:
            term = m_undef.group(1).strip()
            add(
                'undefined_term',
                term,
                f'Undefined term "{term}": not in the active world model vocabulary.',
                f'Define "{term}" first (e.g. "A {term} is a kind of object.") or use an already-defined word.',
            )
        elif 'unit' in msg.lower() or 'dimension' in msg.lower():
            add(
                'unit_mismatch',
                msg,
                f'Unit/dimension mismatch: {msg}',
                'Specify matching units for both sides of the comparison or expression.',
            )
        elif 'type' in msg.lower() or 'kind' in msg.lower() or 'expected' in msg.lower():
            add(
                'type_or_structure_ambiguity',
                msg,
                f'Type or role mismatch: {msg}',
                'Check the argument kinds and phrasing against the world model definitions.',
            )
        elif not issues and msg:
            add(
                'unparsed_statement',
                s[:60],
                f'Could not parse as unambiguous FEL: {msg}',
                'Rewrite using defined terms and one of the accepted FEL patterns shown in examples.',
            )

    return issues


def format_feedback(role: str, errors: list, ambiguities: list, examples: list) -> str:
    """Format a concise, actionable rejection message for chat UIs and steering."""
    who = 'User input' if role == 'user' else 'Assistant reply'
    lines = [f'FEL GATE REJECTED ({who} must be strictly valid FEL):']
    for err in errors[:5]:
        if isinstance(err, dict):
            idx = err.get('statement')
            msg = err.get('reason') or err.get('message') or err.get('error') or json.dumps(err)
            code = err.get('code')
            label = f'[{code}] {msg}' if code else str(msg)
            prefix = f'  - Line {idx + 1}: ' if isinstance(idx, int) else '  - '
            lines.append(f'{prefix}{label}')
        else:
            lines.append(f'  - {err}')
    if ambiguities:
        lines.append('Ambiguities / issues to resolve:')
        for amb in ambiguities[:6]:
            lines.append(f"  - [{amb['kind']}] {amb['reason']} -> {amb['suggestion']}")
    if examples:
        sample = []
        for ex in examples[:3]:
            if isinstance(ex, dict):
                sample.append(ex.get('example') or ex.get('text') or str(ex))
            else:
                sample.append(str(ex))
        if sample:
            lines.append('Valid FEL examples from this world model:')
            for s in sample:
                lines.append(f'  - {s}')
    return '\n'.join(lines)


def _validate_text(text, role: str, env, examples: list) -> dict:
    statements = sentences(text)
    if statements is None:
        err = 'Write 1 to 100 FEL sentences, one per line, with nothing else.'
        amb = [{
            'kind': 'empty_or_malformed',
            'token': '',
            'reason': 'Message is empty or not formatted as FEL sentences.',
            'suggestion': 'Write 1 to 100 declarative FEL sentences ending in ".", one per line.',
        }]
        return {
            'ok': False,
            'role': role,
            'errors': [err],
            'ambiguities': amb,
            'feedback': format_feedback(role, [err], amb, examples),
            'examples': examples,
        }

    errors = []
    ambiguities = []
    for n, statement in enumerate(statements):
        try:
            env.parse(statement)
        except FLError as error:
            ed = {'statement': n, **error.as_dict()}
            errors.append(ed)
            for amb in diagnose_ambiguity(statement, ed, env):
                ambiguities.append({'statement': n, **amb})

    ok = not errors
    return {
        'ok': ok,
        'role': role,
        'errors': errors[:5],
        'ambiguities': ambiguities[:10],
        'feedback': '' if ok else format_feedback(role, errors[:5], ambiguities[:10], examples),
        'examples': examples,
    }


def handle(request):
    checker = Checker(request['worldModelPath'])
    if checker.run() is None:
        errs = checker.errors[:5]
        return {
            'ok': False,
            'role': request.get('operation', 'response'),
            'errors': errs,
            'ambiguities': [],
            'feedback': format_feedback(request.get('operation', 'response'), errs, [], []),
        }
    definitions = [r for r in checker.records.values() if r['kind'] == 'definition']
    examples = input_examples(definitions)
    op = request.get('operation', 'response')
    if op == 'context':
        return {'ok': True, 'role': 'context', 'examples': examples}

    env = checker.fel_environment('9999-12-31T23:59:59Z')
    if op == 'turn':
        user_res = _validate_text(request.get('userText'), 'user', env, examples)
        asst_res = _validate_text(request.get('assistantText'), 'assistant', env, examples)
        ok = user_res['ok'] and asst_res['ok']
        feedback_parts = [p for p in (user_res['feedback'], asst_res['feedback']) if p]
        return {
            'ok': ok,
            'role': 'turn',
            'user': user_res,
            'assistant': asst_res,
            'errors': (user_res['errors'] + asst_res['errors'])[:5],
            'ambiguities': (user_res['ambiguities'] + asst_res['ambiguities'])[:10],
            'feedback': '\n\n'.join(feedback_parts),
            'examples': examples,
        }

    role = 'user' if op == 'user' else 'assistant'
    return _validate_text(request.get('text'), role, env, examples)


def main():
    try:
        result = handle(json.load(sys.stdin))
    except (OSError, ValueError, KeyError) as error:
        result = {'ok': False, 'errors': [str(error)], 'ambiguities': [], 'feedback': str(error)}
    print(json.dumps(result, ensure_ascii=False))
    return 0 if result['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
