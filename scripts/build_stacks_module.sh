#!/bin/zsh
# usage: scripts/build_stacks_module.sh StacksFrontier.X.Y.Z  -- builds the module and all missing Stacks deps, one at a time via leanlock
cd /Users/thomasdifiore/RamanujanWeil
P=.lake/packages/Stacks
order=$(cd $P && python3 - "$1" <<'PY'
import os,re,sys
built='.lake/build/lib/lean/'
seen=set();need=[]
def deps(m):
    p=m.replace('.','/')+'.lean'
    if not os.path.exists(p): return []
    return [x for x in re.findall(r'^(?:public )?import (\S+)',open(p).read(),re.M) if x.startswith('StacksFrontier')]
def visit(m):
    if m in seen: return
    seen.add(m)
    if os.path.exists(built+m.replace('.','/')+'.olean'): return
    for d in deps(m): visit(d)
    need.append(m)
visit(sys.argv[1]); print('\n'.join(need))
PY
)
for mod in ${(f)order}; do
  m=${mod//./\/}; O=$P/.lake/build/lib/lean/$m
  mkdir -p $(dirname $O); echo "BUILD $mod"
  scripts/leanlock.sh --root=$P -o $O.olean -i $O.ilean $P/$m.lean 2>&1 | grep -E "error|LEANLOCK" | head -5
  [ -f $O.olean ] || { echo "FAILED $mod"; exit 1; }
done
echo "DONE $1"
