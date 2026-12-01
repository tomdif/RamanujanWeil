# A3-ord, G7 PicBridge: `PicClassBridge` reduced to a divisor-level bridge (2026-11-17)

This continues `ARITH_DEURING_G7_AJHEIS.md` §4, which left `PicClassBridge W S`
(`Arith/DeuringG7AJCore.lean`) as the single input for Abel–Jacobi and, through
`dGeomGapsAll_of_bridge` / `thetaHeisenbergAll_of_aj`, for Heisenberg.

**Result (pending compilation, see §4).** `PicClassBridge W S` is reduced to `ChartDivisorClass W`, a statement about divisor
classes only: no Jacobian, Picard functor, sheafification or fppf site appears in it.

```lean
theorem picClassBridge_of_chartDivisorClass (h : ChartDivisorClass W₀) (S : Jac.JacSite W₀) :
    PicClassBridge W₀ S
theorem picClassBridgeAll_of_chartDivisorClass
    (h : ∀ (W : WeierstrassCurve K) [W.IsElliptic], ChartDivisorClass W) : PicClassBridgeAll K
```

New files only:

| File | Content |
|---|---|
| `Arith/DeuringG7PicBridgeJac.lean` | closed points of sections; `aj(z) ↦ [x_z] − [O]` in `Cl(E_W)`; `ChartDivisorClass`; the reduction |
| `Arith/DeuringG7PicBridgeAxioms.lean` | audit |

## 1. Route

The route of AJHEIS §4 (restrict invertible modules to `U = Spec k̄[E]`, then `Pic(Spec R) ≅
CommRing.Pic R ≅ Cl(R)`) needs a link that neither Mathlib nor Stacks has: Stacks'
`InvertibleRankOneModule/Basic.lean` records that nothing identifies an invertible module sheaf on
`Spec R` with an invertible `R`-module. The cheaper route goes through **divisor classes**, which
Stacks already identifies with `Pic` on smooth curves:

```
J_W(k̄) ≃+ Pic⁰(E_W)            jacobianPointsAddEquiv           (Stacks)
Pic(E_W) ≃+ Cl(E_W)             curveClassGroupAddEquivSchemePicard (Stacks, Tag 0BE9)
Cl(E_W) →+ Cl(k̄[E])             ρ₀  = ChartDivisorClass           (named, remaining)
```

`ρ = ρ₀ ∘ e.symm ∘ (jacobianPointsAddEquiv ·).1`.

## 2. What is proved (`DeuringG7PicBridgeJac`)

* `secPt s hs`: the closed point of a section `s : Spec k̄ ⟶ E_W` (a section of a separated
  morphism is a closed immersion, `isClosedImmersion_of_comp_eq_id`).
* `ker_section`: `ker s = 𝓘(closure {x_s})` (reduced source; Stacks'
  `ker_eq_vanishingIdeal_of_reduced_closed_immersion`).
* `pull_family`: the Picard class of the degree-one Hilbert family of a test point `m : Spec k̄ ⟶ E_W`
  (`hilbSelf.family`, i.e. `𝒪(graph m)` on `E_W ×_k̄ Spec k̄`), pulled back along
  `E_W ≅ E_W ×_k̄ Spec k̄` (`fieldSelfIso`), is `𝒪_{E_W}(x_s)` (`divisorSchemePicardClass`).
  The comap of the graph ideal along the isomorphism is computed as `ker(graph ≫ fst) = ker s`;
  pullback of an effective Cartier divisor along a dominant map of integral schemes is
  `Stacks.Divisors.schemePullbackClass_picardClass`.
* **`jacobianPoints_aj`** (piece (4)): for every section `z`,
  `(jacobianPointsAddEquiv (z ≫ aj)).1 = [𝒪(x_z)] − [𝒪(O)]` in `Pic(E_W)`. Proof: unfold
  `jacobianPointsAddEquiv` at the test scheme `Spec k̄`, apply
  `Abel.jacobianHomAddEquiv_comp_abelJacobi` (`m^*[𝒪(Δ)] − [c₀]`), `familyClass_family`,
  `picardFieldAddEquiv_toPicardFunctorHom`, then `pull_family` twice.
* `fvpOf_zero`: the zero section is Mathlib's `0`.
* **`picClassBridge_of_chartDivisorClass`**: `ρ(aj z) = ρ₀[x_z] − ρ₀[O] = toClass P_z − toClass 0`.

## 3. What remains: `ChartDivisorClass W`

```lean
def ChartDivisorClass (W₀ : WeierstrassCurve K) [W₀.IsElliptic] : Prop :=
  ∃ ρ₀ : curveClassGroup (Jac.gw W₀) →+ Additive (ClassGroup (Rg (Wbar W₀))),
    ∀ s hs, ρ₀ (QuotientAddGroup.mk (Finsupp.single (secPt s hs) 1)) =
      Point.toClass (fvpEquivPoint W₀ (AlgebraicClosure K) (fvpOf s hs))
```

This is the classical restriction `Cl(E_W) → Cl(k̄[E])`, `∑ n_P [P] ↦ ∏_{P ≠ O} m_P^{n_P}`.
Its content, none of which involves line bundles:

1. every closed point of `E_W` is the point of a unique section (Nullstellensatz, `κ(x) = k̄`);
2. the chart `D₊(z) ×_K k̄ ≅ Spec k̄[E]` (base change of Ihara's `chartZ`), under which closed
   points of `E_W ∖ O` are maximal ideals `m_P = XYIdeal P`;
3. **principal divisors die**: for `f ∈ k̄(E_W)^×`,
   `Scheme.ord_x f = FractionalIdeal.count m_x (f)` at each chart point (the stalk of
   `Spec R` at `m` is `R_m`, a DVR), so `∏ m_x^{ord_x f} = (f)` is principal in `Cl(R)`
   (Mathlib's factorization of fractional ideals in a Dedekind domain).

Item 3 is the genuinely missing general lemma (scheme-theoretic order of vanishing on `Spec R`
for a Dedekind `R` versus Mathlib's `FractionalIdeal.count`). Items 1–2 are bookkeeping.

## 4. Compile status (NOT yet verified) and audit

Work was interrupted when the shared build tree was invalidated by an unrelated local Mathlib
rebuild (about 2,450 Stacks modules out of date). The files are written, but **only part of
`DeuringG7PicBridgeJac.lean` has compiled**:

* **Compiled cleanly** (`lake env lean`, before the rebuild): the instances `isCurve_gw`,
  `smooth_gw` and `isIntegral_Ew`, plus `isClosedImmersion_of_section`, `range_section`, `secPt`
  and `ker_section`. The one error, a wrong namespace for `specAlgebraMap`, is fixed in the file
  (`Stacks.Frobenius.specAlgebraMap`). The definitional checks
  `(Over.post incl).obj (fieldObj k̄) = Over.mk (Spec.map (algebraMap k̄ k̄))`,
  `(Over.post incl).obj curveObj = curveOver` and
  `picardAt T = Stacks.Picard.ofScheme ((Over.pullback _).obj _).left` all hold by `rfl`, and
  `jacobianPointsAddEquiv` accepts `Pt S.J` directly.
* **Never got a full check:** `mOf`, `testMap_mOf_left`, `post_map_mOf`, `testMap_constPt_left`,
  `pull_family`, `jacobianPoints_aj`, `fvpOf`, `curvePtFvp_eq`, `ChartDivisorClass`, `fvpOf_zero`,
  `picClassBridge_of_chartDivisorClass` and `picClassBridgeAll_of_chartDivisorClass`. One run of
  the whole file grew past 8 GB RSS after about 10 CPU-minutes with no messages, and was killed.
  So some step elaborates or kernel-checks very expensively. The likely suspects are the big
  defeq steps in `jacobianPoints_aj`: the `change` that unfolds `jacobianPointsAddEquiv` (the
  Stacks proof of `jacobianFieldPointsAddEquiv_pointBaseChange` uses the same unfolding as
  `rfl`), `simp only [ξ, hcomp]`, and the final `rfl` in `hξ`. A secondary suspect is
  `exact picardModelAddEquiv_picardClass _` in `pull_family`, which has to unify
  `(S.B.inclusion.obj (S.B.obj S.hX)).toRingedSpace` with `(Jac.Ew W₀).toRingedSpace`. The file
  sets `maxHeartbeats 300000` so that an elaboration blow-up shows up as an error location.
  Bisect with `#exit` after `pull_family`, and again inside `jacobianPoints_aj`.

**What still needs compiling, in order** (one `lake env lean` at a time, under the build lock,
with an RSS watchdog):
1. `RamanujanWeil/Arith/DeuringG7PicBridgeJac.lean`. Its imports are `DeuringG7AJCore`,
   `DeuringG7HeisAll` and three Stacks modules:
   `EtaleCohomology.Curves.ClassGroupPicardBaseChange`,
   `PicardScheme.CurvePicard.JacobianPointGroup` and
   `Morphisms.ImmersionsAndAffine.Immersions`.
2. `RamanujanWeil/Arith/DeuringG7PicBridgeAxioms.lean`, the audit: `#print axioms` for
   `secPt`, `ker_section`, `pull_family`, `jacobianPoints_aj`, `fvpOf_zero` and the two
   reductions. Expected result: `[propext, Classical.choice, Quot.sound]`.
3. The final check, `nice -n 10 lake build RamanujanWeil.Arith.DeuringG7PicBridgeAxioms`.

No `sorry`, `admit`, `native_decide` or new axioms appear in either file.
