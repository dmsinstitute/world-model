# WMFS: World Model Format Specification

Format 0.2. Generated from the world model `WMFS_WM/` by `tools/wmfs_spec.py`; the records are the spec and this is a view of them. 200 definitions, 26 hypotheses, 12 observations. Adopted by the owner (david): 0 of 200.

## Status and authorship

This is WMFS draft v0.2, written as a world model in its own format: the folder WMFS_WM. Every rule is a definition record and every reason given for a rule is a hypothesis record, so the spec can be checked by the same verifier as any world model, and changes to it are new records that supersede old ones. Claude wrote every record. A rule marked Proposed is Claude's idea; an unmarked rule is David's decision written down by Claude. None of it is adopted until David agrees to it with an agreement record.

> **Hypothesis**: Writing the spec as a world model keeps the readable spec and the checked rules from drifting apart, and lets changes to the spec be reviewed with the same tools as any world model.

**Reading this spec.** The readable spec is generated from WMFS_WM by tools/wmfs_spec.py, so the document and the records cannot drift apart. Where they differ, the records are the spec. *(Proposed)*

**Reference implementation.** tools/wmfs.py is the reference verifier and tools/fel.py the FEL verifier it runs. A folder this spec accepts and the reference verifier rejects, or the reverse, is a bug in one of them. *(Proposed)*

> **Hypothesis**: Keeping a verifier's record of what it already checked outside the world model, keyed by content and by the verifier's own code, makes checking an unchanged world model nearly free without letting a shared folder claim its own records passed.

## Purpose and scope

WMFS defines how any agent's world model is written down, so it can be read, checked, moved and improved. A world model in this format is a plain folder, with no database required.

**Agents first.** WMFS is for humans, LLMs, and future agent types that are much more efficient than LLMs.

**Reasoning and creativity.** Encyclopedic facts stay out of a world model and are searched for when needed.

**Math.** WMFS must also work as a prover's record of definitions and checked theorems.

**Interpretability.** An agent's beliefs can be read, and their effect on behavior tested by changing them.

**The format and its instances.** WMFS is the format; a world model is one instance of it, in any domain. A hardware world model, WM DMST and the General World Model are all folders of WMFS records checked by the same rules. WMFS takes no position on DMST, RCD, noticing or agency, so someone who rejects all of them can still use it.

> **Hypothesis**: Keeping the format separate from any instance lets people who reject DMST, RCD or noticing still use WMFS, and lets one verifier serve world models in every domain.

## Terms

These terms mean only what these definitions say. Avoid informal synonyms in anything written about WMFS.

| Term | Meaning |
| --- | --- |
| Agent | Anything that holds a world model, named by a bare identifier. WMFS has no theory of agency. |
| Owner | The agent whose world model a record belongs to. |
| Author | The agent that wrote a record. It can differ from the owner. |
| Origin | Whose idea a record's content is: the owner's, the author's, or the author's approved by the owner. Author only says who wrote the record. *(Proposed)* |
| Record | One line in a world model file: a definition, hypothesis or observation. |
| Statement | The text a record asserts or defines. |
| Definition | A record fixing what a term or frame means. It can be useful or not, but not true or false. |
| Axiom | A definition that fixes a formal structure. |
| Assumption | A definition that fixes a frame an agent chooses to reason inside. |
| Hypothesis | A record claiming something that could be wrong. |
| Observation | A record of something the owner actually observed. |
| Testimony | Content another agent signalled. The signal is an observation; its content is a hypothesis. |
| Premise | A record another record was derived from. |
| Claim | All of one owner's hypothesis records with identical statements. |
| Derivation | One hypothesis record's list of premises. Two derivations of a claim are two records. |
| Step distance | How many derivation steps a claim is from observations. |
| Evidence link | A hypothesis saying an observation supports or contradicts a hypothesis. |
| Link | A URL or path to source material held outside the world model. |
| Archive | Removable storage for old observations. |
| Import | A copy of another world model's definitions, kept unchanged in this one and pinned by a digest. *(Proposed)* |
| Release | The owner's record allowing one hypothesis's statement to be exported to one agent. *(Proposed)* |
| Adopted | A definition the owner holds: their own, or one they currently agree to. *(Proposed)* |
| Proposal | A definition in a world model that its owner has not adopted. *(Proposed)* |

## The three parts

A world model is definitions, hypotheses and observations, and nothing else. Each part can fail in a different way and changes by a different rule.

| Part | Scope, failure and change |
| --- | --- |
| Definitions | Shared by agreement. Cannot be wrong, only more or less useful. Change by new versions, by agreement. Core. |
| Hypotheses | Held by the owner, publishable once released. Can be wrong. Change by new records as evidence accumulates. Core. |
| Observations | Private to the owner. Can only be unreliable. Appended, then archivable. Supporting. |

**Definitions assert nothing.** Axioms and assumptions are definitions. A definition must not assert that anything exists or that a frame applies to reality. "Ether" can be defined without error; whether anything fits it is a hypothesis. An assumption such as "sensors are reliable" defines a frame, and "this frame applies here" is a separate hypothesis with its own evidence.

**Hypotheses have no truth status.** The format gives a hypothesis no true or false status. It can be held open indefinitely, even when contradicted, because a contradiction may come from a bad sensor, a wrong side assumption or a misapplied definition. A hypothesis may be about another record, including a claim that what an observation reported is wrong.

**Observations are what was observed.** An observation only has to be something actually observed. Seeing a false headline is a valid observation of the headline, not of its content. Observations are never edited and have no premises.

**Goals.** Goals are not a fourth part: a goal is an ordinary statement using a word that each world model defines. *(Proposed)*

## Chosen and observed

A claim finally rests on two kinds of leaf: what was chosen (axioms, word definitions and assumptions) and what was observed. Most confused arguments happen at the seam between the two, so every leaf of a claim must declare which it is, and the checker keeps them apart.

> **Hypothesis**: Existing tools hold one side each: Lean and Z3 check axioms and deductions, while Python, notebooks and simulators handle data and leave the modeling assumptions in comments, so a format holding both sides with typed leaves is new.

| Leaf | What it is, what a checker verifies and cannot decide, how it breaks |
| --- | --- |
| Axiom or definition | A definition with subkind axiom or word. Chosen, not testable. A checker verifies consistency and entailment: whether the conclusion follows, whether two axioms contradict, whether a premise was smuggled in. It cannot decide which axioms to adopt. Breaks by contradiction, equivocation or a hidden premise. |
| Observation | An observation, carrying its provenance (link, link_sha256, intervention), its uncertainty (measured.uncertainty) and its conditions. A checker verifies fit: whether a measured range lies inside a prediction in the same quantity and unit. It cannot make an observation certain: observations stay approximate and revisable. Breaks when new data contradicts a prediction. |
| Approximation or regime | A definition with subkind assumption, such as "fields are quasi-static" or "noise is Gaussian", optionally with a regime: the ranges of measured quantities inside which the frame is meant to hold. Whether the frame applies here is a separate hypothesis. A checker reports every conclusion that rests on the assumption and uses an observation measured outside its regime. Breaks when a claim steps outside the regime. |
| Checked bridge | Not a leaf but what joins leaves to a claim: a hypothesis whose from lists its premises and whose checked names the verifier, which may be the FEL proof checker, Lean, or an executable test or simulation. A verifier this checker cannot run leaves the bridge reported as unverified. Breaks when its proof or test fails. |

**Every leaf declares its kind.** Following a claim's from links ends only at definitions, which declare their subkind, observations, or hypotheses with no premises. A hypothesis with no premises, no proof and no evidence link is a bare guess: the report counts these (hypotheses_resting_on_nothing) and `wmfs.py leaves WM ID` lists a claim's leaves by kind, with its bridges and whether each is verified. *(Proposed)*

## Statements

Statements are written in FEL (Formal English Language), and WMFS fixes only the minimum needed to parse one. The vocabulary belongs to each world model, as Mathlib's content sits on top of Lean. FEL's own grammar is in the FEL spec.

**Typed words.** Every word is a function with required typed arguments, and all of them must be filled at every use. The FEL verifier checks that a statement is well-formed. Whether it is true is not the verifier's question.

**One standard of formality.** FEL covers English statements. Motor, visual and other non-linguistic knowledge can later get formal languages of its own, held to the same rules: typed arguments, all filled, checked by a verifier.

**Built-in terms.** The built-in terms are A and An, introducing a typed slot as in "A motor M"; named, as in "A battery named battery_1"; object, the root type; and record references, written sha256: followed by 64 hex digits. Everything else comes from the world model's own definitions. Types are plain types with subtyping; WMFS does not use homotopy type theory. *(Proposed)*

**Informal statements.** Until a statement can be checked it carries form informal. Informal statements are legal but are always counted and reported, so the gap stays visible.

**Pinned meaning.** A record with form fel lists in uses the ids of the definition versions its words resolved to. A word means the definition version in force at the record's at time, so an old record keeps the meaning it was written against, and a record written after a word changed that lists the old version is rejected. Informal records omit uses, so format 0.1 ids do not change. *(Proposed)*

> **Hypothesis** *(Proposed)*: Pinning the definition versions a statement used keeps old conclusions meaningful after a word is redefined, and makes a changed meaning visible to review.

**Input examples.** Interfaces accepting statements should offer an example, reference or possible statement in the relevant vocabulary, for humans and LLMs. Rejected input should include a relevant reference when available. References identify their source record; hypothetical examples are labelled as examples. Examples do not assert truth, supply evidence or become records unless explicitly submitted through the normal checking and adoption process. *(Proposed)*

## Records and files

A world model is a folder of append-only JSON Lines files, one record per line: wmfs.json, a definitions folder of any number of .jsonl files, hypotheses.jsonl, observations.jsonl and archived-ids.txt, plus optionally archive/ and proofs/. Records are never edited or reordered, and no raw source files are held.

**Manifest.** wmfs.json holds exactly format (0.1 or 0.2), name and owner, and in format 0.2 optionally imports. *(Proposed)*

**Required fields.** Every field listed for a kind is required. An unused field is null, and any field not listed, as required or optional, is rejected. *(Proposed)*

> **Hypothesis** *(Proposed)*: Requiring every field, with null for unused ones, makes a missing field an error instead of a silent default, so two implementations cannot read the same record differently.

| Kind | Field | Value |
| --- | --- | --- |
| all | `id` | sha256: plus the hash of the record without id. *(Proposed)* |
| all | `kind` | definition, hypothesis or observation. *(Proposed)* |
| all | `owner, author` | Agent identifiers. *(Proposed)* |
| all | `at` | UTC time, as YYYY-MM-DDTHH:MM:SSZ. *(Proposed)* |
| all | `form` | fel or informal. *(Proposed)* |
| all | `text` | The statement. *(Proposed)* |
| all | `origin (optional)` | owner, author or author-approved-by-owner. *(Proposed)* |
| fel records | `uses (required for fel)` | Ids of the definition versions the statement's words resolved to. *(Proposed)* |
| definition | `term` | The word or frame name, with its sense if needed, like river_bank. *(Proposed)* |
| definition | `subkind` | word, axiom or assumption. *(Proposed)* |
| definition | `slots` | List of {name, type}. *(Proposed)* |
| definition | `supersedes` | Earlier version's id, or null. *(Proposed)* |
| definition | `lean (optional, fel)` | One Lean constant the word means, such as Real.sqrt. *(Proposed)* |
| hypothesis | `from` | Premise ids; may be empty. *(Proposed)* |
| hypothesis | `checked` | Null, or {verifier, ref}. *(Proposed)* |
| hypothesis | `prediction` | Null, or {quantity, min, max, unit}. *(Proposed)* |
| hypothesis | `evidence` | Null, or {observation, hypothesis, relation, method}. *(Proposed)* |
| hypothesis | `supersedes (optional)` | One hypothesis this one replaces. *(Proposed)* |
| hypothesis | `retracts (optional)` | Non-empty list of hypotheses or definitions rejected. *(Proposed)* |
| hypothesis | `archives (optional)` | Non-empty list of hypotheses or definitions set aside without rejecting. *(Proposed)* |
| observation | `link` | URL or path to the source, or null. *(Proposed)* |
| observation | `link_sha256` | Hash of what the link pointed to when observed, or null. *(Proposed)* |
| observation | `agreement` | Null, {action, definition} or {action, import, digest}; action is agree or withdraw. *(Proposed)* |
| observation | `intervention (optional)` | What the owner did to bring the observation about, or null if they only watched. *(Proposed)* |
| observation | `release (optional)` | {hypothesis, to}: lets that hypothesis be exported to that agent. *(Proposed)* |

> **Hypothesis** *(Proposed)*: Content hashes as ids let two agents tell whether they hold exactly the same record without trusting each other, which agreement and imports depend on.

**Hashing.** Serialize with keys sorted, no whitespace and UTF-8 text left unescaped. Only strings, integers, booleans, null, lists and objects are allowed. Non-integer numbers are written as strings, so every language computes the same hash. *(Proposed)*

**Links.** The hash lets a reader tell whether the source changed. If a link dies, the statement is what remains. null means the hash was not taken, and a hash is never invented.

**Interventions.** An observation's intervention separates "X was followed by Y" from "doing X produced Y". Omitting the field means this was not recorded, as in format 0.1 records. *(Proposed)*

**Changing status without editing.** Records are never edited. A hypothesis changes the status of earlier records through supersedes, retracts and archives. A definition changes only by a new version whose supersedes names the old one, with the same term. *(Proposed)*

| Kind | Field | Value |
| --- | --- | --- |
| observation | `measured` | Null, or {quantity, value, unit}, optionally with uncertainty: a non-negative number in the same unit, the half-width of the range the true value is believed to lie in. *(Proposed)* |
| observation | `conditions (optional)` | The conditions the observation was made under, such as temperature, setup or instrument settings, or null. *(Proposed)* |
| definition | `regime (optional, assumptions)` | A non-empty list of {quantity, min, max, unit}: the ranges inside which the assumption is meant to hold. Only definitions with subkind assumption may have it. *(Proposed)* |

> **Hypothesis** *(Proposed)*: Putting regime bounds in a structured field instead of prose lets the checker find a conclusion that uses a measurement outside its frame's validity without parsing the frame's statement.

**Uncertainty in computed links.** A computed evidence link compares the measured range, value plus or minus uncertainty, with the prediction: wholly inside supports, wholly outside contradicts, and a range reaching across an end of the prediction cannot be computed and must be judged. *(Proposed)*

> **Hypothesis** *(Proposed)*: Making a straddling measurement a judged link keeps computed links honest: a link is computed only when the comparison does not depend on where in its uncertainty the true value lies.

**Regimes are reported, not errors.** An observation outside an assumption's regime is not an error, because the assumption is still a well-formed frame. The report counts conclusions that rest on an assumption and use such an observation, and `assumptions` lists them per frame. *(Proposed)*

## Derivations and checking

A derivation is a list of pointers to premises, and it can be checked or unchecked. That keeps an agent's everyday inferences light, while a proof is the same record with a checked proof attached.

**Two derivations are never equivalent.** Each derivation is its own record, even with the same statement. Comparing them is rare, so nothing in the format is optimized for it.

**Different is not independent.** Two derivations are different if their ids differ. They are independent only if they rest on no observation in common. Independence is an on-demand query, not a stored field.

**Checked.** checked says how a derivation was verified: null means unchecked; otherwise it names the verifier and points to the proof.

**Theorems.** A theorem is a checked hypothesis with no observations behind it. It has no step distance, and checked is what separates it from an untested guess.

**Proof files.** A proof lives in proofs/<sha256 of the file>.json for the FEL proof checker (verifier fel-0.1) or proofs/<sha256>.lean for a Lean 4 tactic script (verifier fel-lean-0.1). The hash in the name pins the proof, and the proof's last step must be the record's statement, using only premises in from. *(Proposed)*

**Verifiers that cannot run.** A verifier that cannot run a proof, because it does not know the named verifier or Lean is not available, reports that derivation as unverified. Not checked is not wrong. *(Proposed)*

> **Hypothesis**: Checking proofs in the format's own exact checker and leaving Lean optional keeps checking fast enough to run on every change.

**Observations are not axioms.** An observation written in FEL is a named proposition. A conclusion that uses it must list it in from, so trusting an instrument is always an explicit premise and blame can fall on it. Only definitions with subkind axiom are axioms. *(Proposed)*

> **Hypothesis** *(Proposed)*: Treating an observation as a premise rather than an axiom keeps a world model consistent when a reading contradicts a hypothesis: the clash becomes a theorem about those premises, and the instrument can take the blame.

## Step distance

Step distance is part of WMFS, and how much a step discounts a claim is left to each world model. It is computed from the records and never stored.

1. **Observations.** An observation, active or archived, is at distance 0. *(Proposed)*
2. **Definitions.** A definition has no distance and is skipped when it appears as a premise. *(Proposed)*
3. **Derivations.** A derivation's distance is 1 plus its farthest premise, because a chain is only as close to the senses as its weakest link. *(Proposed)*
4. **Ungrounded premises.** If any non-definition premise has no distance, the derivation has none. *(Proposed)*
5. **No premises.** If a derivation has no premises left after skipping definitions, it has no distance. *(Proposed)*
6. **Claims.** A claim's distance is the nearest of its derivations, because any valid derivation alone supports it. *(Proposed)*

> **Hypothesis** *(Proposed)*: Taking the farthest premise within a derivation and the nearest derivation for a claim matches the idea that a chain is only as close to the senses as its weakest link while any one valid derivation suffices.

**No distance is not far.** No distance means ungrounded. It is not the same as far away, and it must not be reported as a large number. *(Proposed)*

**Circular claims.** A premise counts at its claim's distance. Where claims depend on each other, take the smallest consistent values: start every claim at no distance and repeat until nothing changes. *(Proposed)*

## Evidence and updates

The format tracks evidence and never rules on truth. An update adds records. It may change no one's mind, and nothing forces a status change.

**Evidence links are hypotheses.** "This observation contradicts that hypothesis" depends on assumptions about how the two connect, so it can be disputed like any hypothesis. Its evidence field names an observation, which must also be in from; a target hypothesis; a relation, supports or contradicts; and a method, computed or judged.

**Computed links.** computed is allowed only when the target has a prediction, the observation has a measured value of the same quantity and unit, and the relation follows from comparing them: supports when the value is inside the range, ends included, and contradicts otherwise. Either end of the range may be null, but not both. A verifier recomputes it. Everything else is judged. Evidence cannot target a definition. *(Proposed)*

**All evidence travels with the hypothesis.** Any query for a hypothesis's evidence returns every link, supporting and contrary, with archived observations listed by id.

**Doubting an observation adds a hypothesis.** If O1 is "the headline said X" and H1 is X, derived from O1, then doubting it is H2: "X, as reported in O1, is wrong", derived from O2 and O3. The same pattern covers a false source, a misreading and a glitch. Everything built on X points at H1, so a query finds what depends on it, and nothing is rewritten.

**Fitness.** Fitness is correctness to the real world. An agent only sees that through observations, so it is measured by how well hypotheses predict observations they were not built from, and some of those must come from the thing itself. A model scored only on text gets good at predicting what people say.

## Agents, agreement and adoption

Observations cannot be transmitted. If another agent tells you what it saw, your observation is that it said so, and the content enters your world model as a hypothesis.

**Hypotheses about agents.** "A said X" is an observation and "X is wrong" is a hypothesis. "A was mistaken", "A was lying" and "A is unreliable about this topic" are further hypotheses built on those. WMFS has no trust field.

**Shared definitions.** A definition is shared when both agents have agreed to the same version. An agreement is an observation with an agreement field, recording that an agent said agree or withdraw. Agreement observations cannot be archived, because shared meaning depends on them.

**Adopted and proposed.** A definition is adopted when its author and owner are both the world model's owner and it is not imported. Otherwise it is adopted only while the owner's latest agreement about it, or about the current version of an import holding it, says agree. An agreement counts only if the owner wrote it, so no other author can adopt a definition on the owner's behalf. *(Proposed)*

**Authorship is always recorded.** A definition whose author is not its owner is a proposal until the owner has agreed to it. Words in a world model stay the owner's only if a language model cannot add them silently.

**Implanted memories are testimony.** Content encoded into a mind is not an observation by that mind. A record of the procedure lets a later hypothesis say so.

**Automatic adoption.** By default no human is needed to adopt a definition. An autonomous world model's owner is a named gate agent, which writes an ordinary agreement record for each definition that passes its test, so the rule that only the owner's agreement counts still holds. A world model chooses human sign-off instead by making a person its owner. Each agreement statement names the gate that accepted the definition, so everything a faulty gate adopted can be found and withdrawn.

> **Hypothesis**: Automatic adoption by a named gate lets a general world model grow without anyone checking each definition by hand, while keeping every adoption traceable to the gate that made it.

**Testing a new definition.** A recommended policy, not a format rule. A new definition passes if it is well-formed, bottoms out in primitives without circularity, is not equivalent to an existing definition, and separates examples from counterexamples. Its value shows later, in how many statements use it and how much shorter it makes them. *(Proposed)*

**Scoring a new hypothesis.** A recommended policy, not a format rule. A new hypothesis, or a hypothesis that an assumption applies, is kept only if it improves prediction of held-out observations by more than it costs in size, and some of those observations must come from the thing itself and not from text about it. *(Proposed)*

## Imports and releases

A world model can build on others: a company's private world model on open ones, a hardware world model on a general one. Definitions travel by import; hypotheses travel only as released testimony; observations never travel. *(Proposed)*

**Imports.** wmfs.json lists imports as {name, source, digest}. The imported definitions are copied unchanged into definitions/imported/<name>/, so a world model stays one portable folder. They keep their original owner and id; that is the one case where a record's owner differs from the world model's owner, and it is what lets two agents agree to exactly the same version. *(Proposed)*

> **Hypothesis** *(Proposed)*: Copying imported definitions into the folder keeps a world model one portable folder that can be checked offline.

**Import digest.** An import's digest is the SHA-256 of the ids of every record under its folder, sorted and joined by newlines. It pins the exact version. *(Proposed)*

**Updating an import.** Because the source is append-only too, a later import of the same source extends the copied files and never rewrites them, and the digest in wmfs.json changes. The same record reached through two imports is one record, since ids are content hashes. *(Proposed)*

**Agreeing to an import.** Agreeing to thousands of definitions one by one is impractical. An agreement may name an import and its digest in place of a definition, which adopts every definition in that version of the import. A newer version needs a new agreement; the old agreement stays as history and adopts nothing. A later agreement about a single imported definition overrides it for that definition. *(Proposed)*

> **Hypothesis** *(Proposed)*: Agreeing to an import as one record would remove most of the size of an automatically adopted world model, since per-definition agreements are as large as the definitions they adopt.

**Definitions only.** Only definitions are imported. A hypothesis from another world model enters as testimony: your observation that it was published, plus your own hypothesis derived from that. *(Proposed)*

**Releasing a hypothesis.** Hypotheses are private by default, because one can reveal the test results behind it even when the data stays private. An observation with release {hypothesis, to}, written by the owner, allows that hypothesis to be exported to that agent. An export carries the statement, its owner and, for FEL, the definition versions it uses, and never its premises. Exporting without a matching release is refused. *(Proposed)*

> **Hypothesis** *(Proposed)*: A hypothesis can reveal the test results behind it even when the data stays private, so hypotheses must not leave a world model without an explicit release.

## Archiving and size

Old observations can be moved out of a world model at almost no cost, because definitions and hypotheses are what matter. Hypotheses keep pointing at archived observations by id, so step distance and independence still work with the contents gone.

> **Hypothesis** *(Proposed)*: A world model stores about 1 KB per definition or hypothesis, so a one-domain world model with 10k definitions and 100k hypotheses is about 100 MB, WM DMST plus engineering about 1 GB, and broad reasoning across fields 1 to 10 GB, not counting observations.

1. **Copy.** Copy the observation's line unchanged into a .jsonl file under archive/. *(Proposed)*
2. **List.** Add its id to archived-ids.txt. *(Proposed)*
3. **Remove.** Remove its line from observations.jsonl. *(Proposed)*

**Archive order.** This is the one operation that removes a line from a file, and it is done in that order so a crash part-way leaves a copy and never loses the observation. The archive/ folder can then be deleted or stored elsewhere, while archived-ids.txt stays. Agreement observations stay active. *(Proposed)*

> **Hypothesis** *(Proposed)*: Doing the archive steps in the order copy, list, remove means an interrupted archive can leave a duplicate copy but can never lose an observation.

**What is kept.** Encyclopedic facts are not kept, since they are searched for when needed. A page fetched that way becomes an archivable observation with a link, and a hypothesis is kept only if it is reusable. Observations grow with time and not with knowledge, which is why they are archivable.

## Conformance

A verifier either rejects a folder or accepts it with a report, and it never decides whether a hypothesis is true. *(Proposed)*

| Code | Rejected when |
| --- | --- |
| `E_FILE` | wmfs.json is missing or invalid, a required file is missing, a record is in the wrong kind of file, or a 0.1 folder lists imports *(Proposed)* |
| `E_JSON` | A line is not one JSON object, or it holds a non-integer number *(Proposed)* |
| `E_FIELDS` | A required field is missing or an unlisted field is present *(Proposed)* |
| `E_VALUE` | A field has the wrong type or an invalid value *(Proposed)* |
| `E_ID` | id does not match the record's hash *(Proposed)* |
| `E_DUPLICATE` | The same id appears twice, other than one record reached through two imports *(Proposed)* |
| `E_OWNER` | A record has an owner other than the one in wmfs.json and is not imported (in format 0.1, definitions are exempt) *(Proposed)* |
| `E_PREMISE` | An id in from does not resolve to a record or an archived id *(Proposed)* |
| `E_REFERENCE` | A record reference in text does not resolve *(Proposed)* |
| `E_SUPERSEDES` | A definition's supersedes does not name a definition of the same term, or a hypothesis's does not name another hypothesis *(Proposed)* |
| `E_STATUS` | retracts or archives names something other than other hypotheses or definitions *(Proposed)* |
| `E_EVIDENCE` | An evidence link's observation is absent from from or is not an observation, or its target is not a hypothesis *(Proposed)* |
| `E_COMPUTED` | A computed link fails its conditions or its relation does not match the comparison *(Proposed)* |
| `E_AGREEMENT` | An agreement names no known definition or no listed import, or an agreement observation has been archived *(Proposed)* |
| `E_ARCHIVE` | An id is both active and archived, or a record in archive/ is not listed or is not an observation *(Proposed)* |
| `E_IMPORT` | An import entry is malformed, its folder is missing, a folder under definitions/imported/ is not listed, or the records do not match the digest *(Proposed)* |
| `E_RELEASE` | A release names no known hypothesis, or its author is not the owner *(Proposed)* |
| `E_FEL` | A record says fel and fails the FEL verifier (including a wrong uses list or a failed proof), or no FEL verifier is available *(Proposed)* |
| `E_HISTORY` | Compared with an earlier copy, a line changed or vanished other than by archiving *(Proposed)* |

**Append-only needs an earlier copy.** A single folder cannot prove its own history. Given an earlier copy, every definition and hypothesis file must begin with that copy's exact contents, and every earlier observation id must still be active or archived. *(Proposed)*

- the number of records of each kind, and of archived observations *(Proposed)*
- informal statements *(Proposed)*
- proposals: definitions not adopted in this world model, and imports with no current agreement *(Proposed)*
- claims with no distance, and the distribution of the rest *(Proposed)*
- unchecked and checked derivations, and checked ones the verifier could not run *(Proposed)*
- observations with a link but no hash *(Proposed)*
- computed links it could not recompute because the observation is archived *(Proposed)*
- predictions recorded after the observation that scores them *(Proposed)*
- records resting on a superseded definition, directly or through other definitions *(Proposed)*
- released hypotheses *(Proposed)*

## Left to each world model

WMFS records what an agent holds and why, and each world model decides what to do with it. Two world models can disagree on every choice below and still both conform.

| Choice | What WMFS leaves open |
| --- | --- |
| Vocabulary | Every word, including agency and goals. |
| Revision | How to respond when evidence arrives. |
| Reliance | Which hypotheses to act on, since the format assigns no status. |
| Step discount | How much each step lowers a claim's weight. |
| Source trust | Whether and how to discount another agent. |
| Retention | What is worth keeping and when to archive. |
| Dynamics | Any process run over the records. |
| Generation | How new hypotheses are proposed. |

**Advice on source trust.** Advice, not a rule. Doubting a source is normal. It only becomes a self-sealing loop when a verdict that rests on your own hypothesis lowers that source's weight on the evidence that could correct you. A world model can avoid this by scoring a source only on claims settled by independent observations. *(Proposed)*

## Vocabulary in FEL

The words WMFS itself is about, as FEL definitions, so that later rules can be written in FEL and checked instead of staying informal. These are kinds and relations only; the rules above still use them informally. *(Proposed)*

- An agent is a kind of object. (FEL) *(Proposed)*
- A world model is a kind of object. (FEL) *(Proposed)*
- A record is a kind of object. (FEL) *(Proposed)*
- A definition is a kind of record. (FEL) *(Proposed)*
- A hypothesis is a kind of record. (FEL) *(Proposed)*
- An observation is a kind of record. (FEL) *(Proposed)*
- An agent A owns a world model W. (FEL) *(Proposed)*
- A world model W holds a record R. (FEL) *(Proposed)*
- An agent A wrote a record R. (FEL) *(Proposed)*
- A hypothesis H rests on a record P. (FEL) *(Proposed)*
- An agent A agrees to a definition D. (FEL) *(Proposed)*
- An observation O supports a hypothesis H. (FEL) *(Proposed)*
- An observation O contradicts a hypothesis H. (FEL) *(Proposed)*

## Using and populating a world model

This workflow specifies how an agent reads, writes and hands off a world model during a task. A domain can supply a more specific workflow while preserving these distinctions. *(Proposed)*

1. **Establish the task.** Record the request, governing constraints and acceptance checks with their scope and source. Retrieve the active records for the task and follow relevant dependencies before acting. Track missing information explicitly. *(Proposed)*
2. **Record source material.** Append observations for what a source actually says or what an action actually returns. Include the source, time, scope and units where applicable. Treat a request as evidence of what was asked. A calculated result belongs in a hypothesis linked to its inputs. *(Proposed)*
3. **Define only reusable meanings.** Use active definitions first. Add a definition when a term needs a stable shared meaning, and give scope and typed slots where appropriate. Use definitions for meanings and rules of representation. Keep changing state and untested claims in observations or hypotheses. *(Proposed)*
4. **Record conclusions and support.** Put each reusable conclusion in a hypothesis. Record its conditions, exact values and units, and the ids of the source observations and earlier conclusions it uses. Preserve the exact result and any side conditions needed to apply it later. A candidate with incomplete support stays provisional. *(Proposed)*
5. **Verify before relying on a claim.** Use FEL for statements that can be expressed faithfully and check their wording against the vocabulary. Attach a checked derivation when a supported verifier can check the inference. Store other claims explicitly as informal or unchecked and preserve the evidence needed to revisit them. Passing a wording check alone establishes well-formedness. *(Proposed)*
6. **Apply results and check the outcome.** Before using a prior result, confirm its scope, assumptions and current status. Recompute a consequential bound or acceptance condition when inputs or definitions changed. Record the actual outcome and link it to the relevant hypothesis or prediction. *(Proposed)*
7. **Correct and hand off.** Append corrections with sources and use supersession or retraction for claims that no longer apply. Revisit downstream conclusions that depended on the old claim. At a session boundary carry forward the relevant active conclusions, assumptions, evidence references and unresolved checks so a fresh session can resume. *(Proposed)*

**Worked example.** For a battery test, define what the task means by an acceptable voltage. Record the timestamped meter reading as an observation. Record the conclusion that the reading meets the bound as a hypothesis linked to the definition and reading, with the checked comparison when available. If the meter is recalibrated and the corrected reading changes the result, append the corrected observation and a replacement assessment. Carry the current assessment, the test conditions and any unresolved calibration checks into the next session. *(Proposed)*

## Open questions

These need the owner's decision; until then the draft takes the stated default.

- should WMFS fix a calculation for step distance at all? David did not specify one; the draft's default is the farthest premise within a derivation and the nearest derivation for a claim.
- are goals only ordinary statements, with no fourth part? This was inferred from putting goal in the word list; the draft's default is yes.
- must a definition avoid asserting existence, so that assumptions become frames plus a separate hypothesis? The draft's default is yes.
- does an agreement have to be written by the owner to count? The draft's default is yes.
- how do two agents translate between definitions that only partly match? Not specified; an explicit translation record is the likely answer.
- should the format 0.2 additions (imports, agreeing to an import, releases, origin, status fields, interventions, uses and the Lean fields) all be adopted as they stand? They are implemented in the reference verifier but are Claude's proposals.

## Tentative ideas

Tentative, not part of WMFS: well-formed FEL statements could be the points of a background space, with three coupled flow fields on it. D is a word unpacking into its definition, an exact rewrite. H is "given this, expect that", probabilistic, filling in unseen regions. O is what actually followed, sparse, time-stamped and only where the agent has been. Surprise would be the local mismatch between H and O, and step distance the distance from O along the flow. It needs a metric on statements, or H cannot reach unseen ones. Nothing in the format would change, because the fields could be computed from the records as three weighted directed edge sets.

## Decisions and evidence

The observations the rules and reasons rest on.

- On 2026-11-08 David decided the design of WMFS in one conversation with Claude: a world model is a folder of definitions, hypotheses and observations; observations cannot be transmitted; definitions are shared by agreement; old observations can be archived; records are append-only. The draft he reviewed marked every detail he did not decide as Proposed.
- On 2026-11-08 David described the product: any strong LLM plus the FEL verifier plus open world models plus the customer's private world model, with the format and verifier open source.
- On 2026-11-08 David raised the idea of FEL statements as a background space, with definitions, hypotheses and observations as flow fields on it, and did not decide it.
- On 2026-11-09 David decided that definitions which pass the automatic test are adopted with no human needed, as the main default.
- On 2026-11-12 David named the statement language FEL, Formal English Language, replacing FL everywhere.
- On 2026-11-14 Claude measured the GWM folder: 69,306 definitions in 28,157,328 bytes (406 bytes each) and 69,306 gate agreement observations in 31,784,845 bytes (459 bytes each).
- On 2026-11-14 David said "Lean is useless if its slow. This can be in a json file" and "Dont use lean if it takes significant compute".
- On 2026-11-14 David said that nothing unchanged should be checked twice.
- On 2026-11-14 David said that the goal is to finish WMFS, the spec and the software implementing it, and that "The wmfs should also be in the format of a wm".
- On 2026-11-14 David said: "wmfs is the world model format spec. You can have a hardware wm".
- On 2026-11-14 the reference checker took about 11 s to check the 69k-definition GWM the first time and about 0.8 s when nothing had changed.
- On 2026-11-21 David asked that WMFS keep what is chosen (axioms, definitions, assumptions with their regimes) apart from what is observed (observations with provenance, uncertainty and conditions), joined by checked bridges, with every leaf of a claim declaring which it is, and that this be added where WMFS lacked it.

- Evidence (supports, judged): The GWM measurement supports the size estimate's order of magnitude: 406 bytes per definition is below the 1 KB guess but within a factor of three. The estimate stated no range, so this is a judgment, not a preregistered test.

## Record ids

To adopt a rule, the owner runs `wmfs.py agree WMFS_WM ID`; to change one, anyone adds a new version whose `supersedes` names it.

| Term | Id |
| --- | --- |
| § Status and authorship | `sha256:a6df21e3ba53` |
| rule: Reading this spec | `sha256:a5dae9d75138` |
| rule: Reference implementation | `sha256:be6c0e5d636f` |
| § Purpose and scope | `sha256:c34b59e2271d` |
| rule: Agents first | `sha256:e118bfeda6f3` |
| rule: Reasoning and creativity | `sha256:e2e6cf1b9ca4` |
| rule: Math | `sha256:c1670e3a929d` |
| rule: Interpretability | `sha256:d976959449bb` |
| rule: The format and its instances | `sha256:e5e841bbe146` |
| § Terms | `sha256:29e069aa652f` |
| term: Agent | `sha256:8342ee495ea9` |
| term: Owner | `sha256:034dca956745` |
| term: Author | `sha256:233b72c55302` |
| term: Origin | `sha256:7a52f6050ee7` |
| term: Record | `sha256:30bceb194f13` |
| term: Statement | `sha256:4d0bf019e83a` |
| term: Definition | `sha256:42d66b18d86d` |
| term: Axiom | `sha256:d8eebd407b65` |
| term: Assumption | `sha256:c1ef1203274a` |
| term: Hypothesis | `sha256:f5948003074e` |
| term: Observation | `sha256:30ce76e22fdf` |
| term: Testimony | `sha256:cd6793ba0bf9` |
| term: Premise | `sha256:1bdda7c7c910` |
| term: Claim | `sha256:62fbd1a7ce56` |
| term: Derivation | `sha256:5041545e8f50` |
| term: Step distance | `sha256:b8444fdac567` |
| term: Evidence link | `sha256:f126d9eeb23d` |
| term: Link | `sha256:0ad7690e4c3d` |
| term: Archive | `sha256:6c91b33843c1` |
| term: Import | `sha256:4eb6420e4f9a` |
| term: Release | `sha256:6777658092b7` |
| term: Adopted | `sha256:37d39db70ccc` |
| term: Proposal | `sha256:697c24a78bd8` |
| § The three parts | `sha256:f64982bdfa23` |
| part: Definitions | `sha256:9c597dd16bd5` |
| part: Hypotheses | `sha256:7998bd8f5e25` |
| part: Observations | `sha256:da207143394e` |
| rule: Definitions assert nothing | `sha256:e4ad12573c80` |
| rule: Hypotheses have no truth status | `sha256:ea4ab62bca9d` |
| rule: Observations are what was observed | `sha256:7f453c277d97` |
| rule: Goals | `sha256:b5c90ac86787` |
| § Chosen and observed | `sha256:fb43394c4d85` |
| leaf: Axiom or definition | `sha256:37550f7f29a2` |
| leaf: Observation | `sha256:436626a7e1ba` |
| leaf: Approximation or regime | `sha256:de4662fe2e1e` |
| leaf: Checked bridge | `sha256:90788c05bf41` |
| rule: Every leaf declares its kind | `sha256:dce74def8522` |
| § Statements | `sha256:c69d2dc30f3b` |
| rule: Typed words | `sha256:599c1b9a56c5` |
| rule: One standard of formality | `sha256:3da7f891dc75` |
| rule: Built-in terms | `sha256:0d0f8d719b01` |
| rule: Informal statements | `sha256:59a9b2c793f7` |
| rule: Pinned meaning | `sha256:1f826ea7720f` |
| rule: Input examples | `sha256:7a16edb17b71` |
| § Records and files | `sha256:f6084e4d3bcf` |
| rule: Manifest | `sha256:3bac0931702a` |
| rule: Required fields | `sha256:8e60eb94d9db` |
| field: all.id | `sha256:ac550a7f420a` |
| field: all.kind | `sha256:b751dc873dec` |
| field: all.owner, author | `sha256:a3612c41dc63` |
| field: all.at | `sha256:c47d73df8a2e` |
| field: all.form | `sha256:0e08f2aa3c57` |
| field: all.text | `sha256:b61f53e2b305` |
| field: all.origin (optional) | `sha256:4d45e7b16e93` |
| field: fel records.uses (required for fel) | `sha256:396f6ad8b9cf` |
| field: definition.term | `sha256:d45f85e52805` |
| field: definition.subkind | `sha256:fecfb422bb18` |
| field: definition.slots | `sha256:05f02b93c0ab` |
| field: definition.supersedes | `sha256:94163bd9508a` |
| field: definition.lean (optional, fel) | `sha256:6522ded71fd1` |
| field: hypothesis.from | `sha256:2ca6d41acdc2` |
| field: hypothesis.checked | `sha256:41a46c0cd1b5` |
| field: hypothesis.prediction | `sha256:36ef01116bf2` |
| field: hypothesis.evidence | `sha256:f09ab05f64cf` |
| field: hypothesis.supersedes (optional) | `sha256:a3ee9e0ccc83` |
| field: hypothesis.retracts (optional) | `sha256:4cdb02d3605a` |
| field: hypothesis.archives (optional) | `sha256:82e280abd8fa` |
| field: observation.link | `sha256:9289e791f993` |
| field: observation.link_sha256 | `sha256:59546a318f32` |
| field: observation.agreement | `sha256:9783b0514f37` |
| field: observation.intervention (optional) | `sha256:68f55fb481a5` |
| field: observation.release (optional) | `sha256:36c114afb1d4` |
| rule: Hashing | `sha256:80d36185e476` |
| rule: Links | `sha256:43ada46686d3` |
| rule: Interventions | `sha256:4fbcb8cb9cc5` |
| rule: Changing status without editing | `sha256:0893963c6944` |
| field: observation.measured | `sha256:e64cb2a063a6` |
| field: observation.conditions (optional) | `sha256:1d697d127d30` |
| field: definition.regime (optional, assumptions) | `sha256:9a1b84811671` |
| rule: Uncertainty in computed links | `sha256:b92f637fdeb8` |
| rule: Regimes are reported, not errors | `sha256:0ec060869879` |
| § Derivations and checking | `sha256:4411538e7e03` |
| rule: Two derivations are never equivalent | `sha256:e374e19db0b6` |
| rule: Different is not independent | `sha256:463e3deb9cb2` |
| rule: Checked | `sha256:e22aa428c85c` |
| rule: Theorems | `sha256:80362b14a05a` |
| rule: Proof files | `sha256:7c33358d155a` |
| rule: Verifiers that cannot run | `sha256:62950f1b9232` |
| rule: Observations are not axioms | `sha256:816597f86f44` |
| § Step distance | `sha256:39efdcc55abe` |
| step: Observations | `sha256:e53320cbd9f1` |
| step: Definitions | `sha256:fe1adcc8e284` |
| step: Derivations | `sha256:1da05fde4af3` |
| step: Ungrounded premises | `sha256:c1331a20f16a` |
| step: No premises | `sha256:eb950228de84` |
| step: Claims | `sha256:d42c861b45e3` |
| rule: No distance is not far | `sha256:f862de6e0c49` |
| rule: Circular claims | `sha256:1b72c4d412fd` |
| § Evidence and updates | `sha256:a862536fe459` |
| rule: Evidence links are hypotheses | `sha256:3048230eac36` |
| rule: Computed links | `sha256:3f30753109d8` |
| rule: All evidence travels with the hypothesis | `sha256:f1a76273471c` |
| rule: Doubting an observation adds a hypothesis | `sha256:a3296c82ce4b` |
| rule: Fitness | `sha256:d5803d75f977` |
| § Agents, agreement and adoption | `sha256:9c6ca4e3628c` |
| rule: Hypotheses about agents | `sha256:580ea6724659` |
| rule: Shared definitions | `sha256:aa5702229fc6` |
| rule: Adopted and proposed | `sha256:9f7ddda454e1` |
| rule: Authorship is always recorded | `sha256:8f7dd74f2108` |
| rule: Implanted memories are testimony | `sha256:0fd1b0161893` |
| rule: Automatic adoption | `sha256:08102b9e5f1f` |
| rule: Testing a new definition | `sha256:0f0c25a850e9` |
| rule: Scoring a new hypothesis | `sha256:5effe4d2bb3a` |
| § Imports and releases | `sha256:ec4e95c5da6f` |
| rule: Imports | `sha256:d5ac42f406b1` |
| rule: Import digest | `sha256:c7397451da3d` |
| rule: Updating an import | `sha256:a2aac6f26f61` |
| rule: Agreeing to an import | `sha256:2f5fb078acee` |
| rule: Definitions only | `sha256:0880463ce0de` |
| rule: Releasing a hypothesis | `sha256:37594ba03359` |
| § Archiving and size | `sha256:e05cc406b479` |
| step: Copy | `sha256:2c74d24ee9da` |
| step: List | `sha256:968ee887742c` |
| step: Remove | `sha256:c518d045b656` |
| rule: Archive order | `sha256:ee44922119da` |
| rule: What is kept | `sha256:1345b61df8da` |
| § Conformance | `sha256:685c8f2b00f0` |
| error: E_FILE | `sha256:8554e0e04d7c` |
| error: E_JSON | `sha256:48c2b5cee551` |
| error: E_FIELDS | `sha256:4c5e443ac669` |
| error: E_VALUE | `sha256:f69959583dbf` |
| error: E_ID | `sha256:00332fb9f234` |
| error: E_DUPLICATE | `sha256:dd789a6d8891` |
| error: E_OWNER | `sha256:87097fb50231` |
| error: E_PREMISE | `sha256:5fdb367b2fdd` |
| error: E_REFERENCE | `sha256:4517b8209a12` |
| error: E_SUPERSEDES | `sha256:d1007e722863` |
| error: E_STATUS | `sha256:5a6883cdc71f` |
| error: E_EVIDENCE | `sha256:d5bde74d4c16` |
| error: E_COMPUTED | `sha256:4499bec81fc1` |
| error: E_AGREEMENT | `sha256:be36b236e372` |
| error: E_ARCHIVE | `sha256:fe10c8caec80` |
| error: E_IMPORT | `sha256:707fb1e373f8` |
| error: E_RELEASE | `sha256:6e94cf0b1317` |
| error: E_FEL | `sha256:3d4e28abcfe4` |
| error: E_HISTORY | `sha256:816f14b87d2c` |
| rule: Append-only needs an earlier copy | `sha256:4c227897965a` |
| report: the number of records of each kind, and of archived observations | `sha256:6736ed31eeb4` |
| report: informal statements | `sha256:23800aa8b3bd` |
| report: proposals: definitions not adopted in this world model, and imports with no current agreement | `sha256:df606fd43ff9` |
| report: claims with no distance, and the distribution of the rest | `sha256:4fe4f2da503b` |
| report: unchecked and checked derivations, and checked ones the verifier could not run | `sha256:950993a5c4e2` |
| report: observations with a link but no hash | `sha256:9a6dbdc8ca1e` |
| report: computed links it could not recompute because the observation is archived | `sha256:d43bfbac3ffa` |
| report: predictions recorded after the observation that scores them | `sha256:b3f4236ce400` |
| report: records resting on a superseded definition, directly or through other definitions | `sha256:ede39462a737` |
| report: released hypotheses | `sha256:1d0b1446d1f7` |
| § Left to each world model | `sha256:a42df0b5d10a` |
| choice: Vocabulary | `sha256:417552480562` |
| choice: Revision | `sha256:614791a72dc3` |
| choice: Reliance | `sha256:a401a7135825` |
| choice: Step discount | `sha256:28506310ff50` |
| choice: Source trust | `sha256:2ac80c83cce7` |
| choice: Retention | `sha256:c986af751b92` |
| choice: Dynamics | `sha256:670d34b41d38` |
| choice: Generation | `sha256:95c14d59ceb1` |
| rule: Advice on source trust | `sha256:6b13f85076a5` |
| § Vocabulary in FEL | `sha256:6d188f3fe47c` |
| agent | `sha256:c5abd19b3e3d` |
| world model | `sha256:6ae3d8b829fa` |
| record | `sha256:826420a86232` |
| definition | `sha256:ecb6bc579762` |
| hypothesis | `sha256:95d12f4308db` |
| observation | `sha256:1c77f6ea02a7` |
| owns | `sha256:0239448326ac` |
| holds | `sha256:6d34f5d48bad` |
| wrote | `sha256:e2f36effa2b0` |
| rests_on | `sha256:20d4a4ca4351` |
| agrees_to | `sha256:15edb8281ec7` |
| supports | `sha256:a1ac11823323` |
| contradicts | `sha256:f5e2baca1761` |
| § Using and populating a world model | `sha256:81f7df88732e` |
| step: Establish the task | `sha256:2e157fac4934` |
| step: Record source material | `sha256:ebb70c07b5e6` |
| step: Define only reusable meanings | `sha256:9b68051c680e` |
| step: Record conclusions and support | `sha256:593c431ee824` |
| step: Verify before relying on a claim | `sha256:afb4e01d536a` |
| step: Apply results and check the outcome | `sha256:05f2dcc43cac` |
| step: Correct and hand off | `sha256:5bdaed40a02f` |
| rule: Worked example | `sha256:0e0aacdd48bb` |
