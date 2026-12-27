import re,sys,pathlib
src=pathlib.Path(sys.argv[1]).read_text()
txt=pathlib.Path(sys.argv[2]).read_text()
names=re.findall(r'^#print axioms (\S+)',src,re.M)
rows=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",txt,re.M)
assert len(names)==len(set(names))==77
assert [s for s,_ in rows]==names
assert 'sorryAx' not in txt
for name,s in rows:
    assert {a for a in s.split(', ') if a} <= {'propext','Classical.choice','Quot.sound'},(name,s)
print("PASS",len(rows),"standard-only axiom reports, including",sum(x.startswith('OddSeries419.') for x in names),"new declarations")
