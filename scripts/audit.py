"""Fail closed on missing, incomplete or nonstandard axiom reports."""
from pathlib import Path
import re, sys
sources = sorted(Path('Entry21').glob('*.lean'))
names=set()
for file in sources:
    src=file.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe)\b',src):
        raise SystemExit(f'Unexpected declaration in {file}')
    names.update('Entry21.'+n for n in re.findall(r'^theorem (\w+)',src,re.M))
audit=Path(sys.argv[1]).read_text()
reported=set()
for name,values in re.findall(r"'(Entry21\.\w+)' depends on axioms: \[([^\]]*)\]",audit):
    extra=set(a.strip() for a in values.split(','))-{'propext','Classical.choice','Quot.sound'}
    if extra: raise SystemExit(f'{name}: unexpected dependencies {extra}')
    reported.add(name)
reported.update(re.findall(r"'(Entry21\.\w+)' does not depend on any axioms",audit))
if not names or names!=reported: raise SystemExit(f'Audit mismatch: {names ^ reported}')
print(f'Checked all {len(names)} theorem reports across {len(sources)} modules.')
