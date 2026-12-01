#!/bin/zsh
# Serialized Lean compile for RamanujanWeil (36 GB machine: ONE heavy Lean at a time).
# usage: scripts/leanlock.sh RamanujanWeil/Arith/File.lean [-o out.olean -i out.ilean]
# Waits for the lock AND for no other `lean` process; kills the compile above 29 GB RSS.
cd /Users/thomasdifiore/RamanujanWeil || exit 2
LOCK=/Users/thomasdifiore/RamanujanWeil/.leanlock
while true; do
  if mkdir "$LOCK" 2>/dev/null; then echo $$ > "$LOCK/pid"; break; fi
  owner=$(cat "$LOCK/pid" 2>/dev/null)
  if [ -n "$owner" ] && ! kill -0 "$owner" 2>/dev/null; then rm -rf "$LOCK"; continue; fi
  sleep 20
done
trap 'rm -rf "$LOCK"' EXIT INT TERM
while pgrep -f "^lean .*(RamanujanWeil|StacksFrontier|claude-501)" >/dev/null; do sleep 20; done
target="${@[-1]}"
start=$(date +%s)
nice -n 10 lake env lean "$@" &
lp=$!
while kill -0 $lp 2>/dev/null; do
  sleep 20
  c=$(pgrep -f "^lean .*${target:t}" | head -1)
  if [ -n "$c" ]; then
    r=$(ps -o rss= -p $c | tr -d ' ')
    if [ "${r:-0}" -gt 29000000 ]; then kill $c; echo "LEANLOCK: KILLED at ${r} KB (memory guard)"; fi
  fi
done
wait $lp; rc=$?
echo "LEANLOCK: done rc=$rc in $(( $(date +%s)-start ))s"
exit $rc
