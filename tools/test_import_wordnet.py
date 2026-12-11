import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from import_wordnet import ROOT, article, extend, name_all


class Extension(unittest.TestCase):
    def test_existing_names_survive_collisions_and_repeat_import(self):
        synsets = {
            ROOT: SimpleNamespace(lemmas=['entity'], hypernyms=[]),
            '1': SimpleNamespace(lemmas=['part'], hypernyms=[ROOT]),
            '2': SimpleNamespace(lemmas=['butt'], hypernyms=['1']),
            '3': SimpleNamespace(lemmas=['tip'], hypernyms=['2']),
        }
        senses = {'entity': ROOT, 'part': '1', 'tip': '3'}
        names = name_all(synsets, senses, list(synsets))
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            (folder / 'definitions').mkdir()
            path = folder / 'definitions/gate.jsonl'
            records = [
                {'term': 'part', 'text': 'A part is a kind of object.'},
                {'term': 'butt_part', 'text': 'A butt_part is a kind of object.'},
                {'term': 'butt_part2', 'text': 'A butt_part2 is a kind of part.'},
                {'term': 'tip', 'text': 'A tip is a kind of object.'},
            ]
            def write():
                path.write_text(''.join(json.dumps(r) + '\n' for r in records))
            write()
            resolved, stated = extend(synsets, senses, names, folder)
            self.assertEqual(stated, {'1', '2'})
            self.assertEqual(resolved['2'], 'butt_part2')
            self.assertNotEqual(resolved['3'], 'tip')
            for offset in resolved.keys() - stated - {ROOT}:
                term = resolved[offset]
                parent = resolved[synsets[offset].hypernyms[0]]
                records.append({'term': term, 'text': f'{article(term)} {term} is a kind of {parent}.'})
            write()
            repeated, stated = extend(synsets, senses, names, folder)
            self.assertEqual(stated, {'1', '2', '3'})
            self.assertEqual(repeated, resolved)


if __name__ == '__main__':
    unittest.main()
