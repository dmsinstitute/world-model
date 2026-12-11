import testcache  # noqa: F401
import unittest
from pathlib import Path
from fel_response import handle

BATTERY = str(Path(__file__).resolve().parent.parent / 'examples/battery')


class Response(unittest.TestCase):
    def test_context_has_examples(self):
        result = handle({'operation': 'context', 'worldModelPath': BATTERY})
        self.assertTrue(result['ok'])
        self.assertTrue(result['examples'])

    def test_accepts_well_formed_statement_without_adopting_it(self):
        folder = Path(BATTERY)
        before = {p: p.read_bytes() for p in folder.rglob('*') if p.is_file()}
        self.assertTrue(handle({'worldModelPath': BATTERY, 'text': '["battery_1 is safe."]'})['ok'])
        self.assertEqual(before, {p: p.read_bytes() for p in folder.rglob('*') if p.is_file()})

    def test_accepts_one_sentence_per_line(self):
        text = 'battery_1 is safe.\n\nThe voltage of battery_1 is at most 16.8 V.\n'
        self.assertTrue(handle({'worldModelPath': BATTERY, 'text': text})['ok'])

    def test_rejects_prose_unknown_words_and_empty_response(self):
        for text in ('Sure! battery_1 is safe, I think.', 'battery_1 is magical.', '["battery_1 is magical."]', '[]', '[42]', '  '):
            with self.subTest(text=text):
                result = handle({'worldModelPath': BATTERY, 'text': text})
                self.assertFalse(result['ok'])
                self.assertTrue(result['errors'])
                self.assertTrue(result['feedback'])

    def test_missing_world_model_fails_closed(self):
        self.assertFalse(handle({'worldModelPath': '/not/a/world/model', 'text': '["battery_1 is safe."]'})['ok'])

    def test_two_way_user_and_assistant_strict_fel(self):
        # Both user and assistant in valid FEL -> accepted
        ok_turn = handle({
            'worldModelPath': BATTERY,
            'operation': 'turn',
            'userText': 'The voltage of battery_1 is at most 16.8 V.',
            'assistantText': 'battery_1 is safe.',
        })
        self.assertTrue(ok_turn['ok'])
        self.assertTrue(ok_turn['user']['ok'])
        self.assertTrue(ok_turn['assistant']['ok'])
        self.assertEqual(ok_turn['feedback'], '')

        # User speaks prose -> rejected even when assistant is valid FEL
        bad_user = handle({
            'worldModelPath': BATTERY,
            'operation': 'turn',
            'userText': 'Is it usually fine if the voltage is <= 16.8 V?',
            'assistantText': 'battery_1 is safe.',
        })
        self.assertFalse(bad_user['ok'])
        self.assertFalse(bad_user['user']['ok'])
        self.assertTrue(bad_user['assistant']['ok'])
        kinds = {a['kind'] for a in bad_user['user']['ambiguities']}
        self.assertIn('ungrounded_reference', kinds)
        self.assertIn('vague_term', kinds)
        self.assertIn('prose_question', kinds)
        self.assertIn('non_fel_operator', kinds)
        self.assertIn('User input must be strictly valid FEL', bad_user['feedback'])

        # Assistant speaks prose -> rejected even when user is valid FEL
        bad_asst = handle({
            'worldModelPath': BATTERY,
            'operation': 'turn',
            'userText': 'battery_1 is safe.',
            'assistantText': 'Sure! That looks good to me.',
        })
        self.assertFalse(bad_asst['ok'])
        self.assertTrue(bad_asst['user']['ok'])
        self.assertFalse(bad_asst['assistant']['ok'])
        kinds = {a['kind'] for a in bad_asst['assistant']['ambiguities']}
        self.assertIn('conversational_prose', kinds)
        self.assertIn('ungrounded_reference', kinds)
        self.assertIn('vague_term', kinds)
        self.assertIn('Assistant reply must be strictly valid FEL', bad_asst['feedback'])

    def test_user_ambiguity_diagnostics_specific_categories(self):
        # Missing quantifier on conditional rule
        res_cond = handle({
            'worldModelPath': BATTERY,
            'operation': 'user',
            'text': 'If voltage is at most 16.8 V then battery_1 is safe.',
        })
        self.assertFalse(res_cond['ok'])
        self.assertIn('missing_quantifier', {a['kind'] for a in res_cond['ambiguities']})

        # Missing trailing period + undefined term
        res_period = handle({
            'worldModelPath': BATTERY,
            'operation': 'user',
            'text': 'battery_1 is magical',
        })
        self.assertFalse(res_period['ok'])
        self.assertIn('missing_period', {a['kind'] for a in res_period['ambiguities']})


if __name__ == '__main__':
    unittest.main()
