#!/bin/zsh
# Build missing Stacks modules (PolarizationSeesaw chain) one at a time through leanlock.
cd /Users/thomasdifiore/RamanujanWeil
P=.lake/packages/Stacks
for m in \
 AlgebraicGeometry/Variety/Curve/CurvePower \
 AlgebraicGeometry/Variety/NumericalIntersections/ClosedImmersionTransport \
 AlgebraicGeometry/Variety/Curve/CurvePowerDivisors \
 AlgebraicGeometry/PicardScheme/CurvePicard/JacobianPullback \
 AlgebraicGeometry/Variety/Curve/CurveMapDegree \
 AlgebraicGeometry/PicardScheme/CurvePicard/JacobianTrace \
 AlgebraicGeometry/Variety/Curve/GraphDivisor \
 AlgebraicGeometry/Variety/Curve/GraphFibreDegree \
 AlgebraicGeometry/Variety/Curve/CurvePowerRestriction \
 AlgebraicGeometry/PicardScheme/CurvePicard/CurvePowerSite \
 AlgebraicGeometry/Variety/Curve/CurvePowerSumMap \
 AlgebraicGeometry/GroupScheme/AbelianVariety/TraceFromDegree \
 AlgebraicGeometry/Variety/Curve/CurvePowerTrace \
 AlgebraicGeometry/Variety/Curve/CurvePowerSection \
 AlgebraicGeometry/PicardScheme/CurvePicard/PolarizationSeesaw; do
  O=$P/.lake/build/lib/lean/StacksFrontier/$m
  if [ -f $O.olean ]; then echo "SKIP $m"; continue; fi
  mkdir -p $(dirname $O)
  echo "BUILD $m"
  scripts/leanlock.sh --root=$P -o $O.olean -i $O.ilean $P/StacksFrontier/$m.lean 2>&1 | grep -E "error|LEANLOCK" | head -5
  [ -f $O.olean ] || { echo "FAILED $m"; exit 1; }
done
echo "STACKS CHAIN DONE"
