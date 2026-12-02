# Finishing Deligne: plan from the frontier (2026-11-25)

> **DONE 2026-12-01.** All eight Props are discharged. `RamanujanWeil.Arith.TFinal.deligneBound : RamanujanTau.DeligneBound` uses standard axioms only ([TFinal_Deligne.lean](../RamanujanWeil/Arith/TFinal_Deligne.lean)). The Θ-stack (`ThetaDichotomyLvl`, `ThetaAlbaneseLvl`) was finished in 10 agent rounds; the leaf ledger is [THETA_STATUS.md](THETA_STATUS.md). A full `lake build` (31,316 jobs) passed the same day. The result rests on AxiomMath Stacks and Weil as proved foundations ([DEPENDENCY_FOOTPRINT.md](DEPENDENCY_FOOTPRINT.md)). The plan and log below are kept as history.

`Arith/DeligneFrontier.lean` (`Frontier.deligneBound_of_frontier`, standard axioms) proves
`RamanujanTau.DeligneBound` from eight named Props at every `GF(p, n)`. This file is the working
plan for discharging them, ordered cheapest first (asset survey 2026-11-25).

| # | Prop | Size | Route | Key existing assets |
|---|---|---|---|---|
| 1 | `Genus2HypUnique` | **PROVED 11-25** (`Arith/Genus2HypUniqueProof.lean`, standard axioms) | degree-2 pole divisors `D, D'` of `x, x'`; `h⁰(D+D') = 3` (deg 4 ≥ 2g−1); dependency of `1, x, x', xx'` gives `x'` Möbius in `x` | `Stacks.Zeta.{rrSpace, mem_rrSpace, h0_eq_of_le, finrank_rrSpace, divOf, degree_divOf}`; 0AYZ `invertibleCurveDegree_pullback_eq_degreeOver_mul`; `exists_hom_functionFieldMap_eq`; `degreeOver_eq_finrank` |
| 2 | `Genus2HypNormal` | **PROVED 11-25** (`Arith/Genus2HypNormalCurve.lean` + `Genus2HypUniqueProof.lean`) | via #1, `x` is the canonical-pencil `S.x`; integral `z` lies in `Γ(U₀)` (normal affine), hence in `V m`, and `V m = span{xⁱ, xʲ y}` by dimension | repo `Genus2.Pencil.Setup` (`finrank_V`, `exists_mem_V_of_ample`, `isAffineOpen_U`); Stacks `isIntegrallyClosed_sections` |
| 3 | `Genus2FixedModel` | **PROVED 11-25** (`Arith/G2FixedModel{Alg,Curve,Base,Main}.lean`) | 0BY1 model of `K(x₀, y₀)`; base change; `k̄ ⊗ K(C) ≅ k̄(X)` | `normalProjectiveCurveToCurve_essSurj`, `NonsingularProjectiveModel.{exists_iso, smooth_structureMap}`, `exists_iso_pullback_of_smooth_model`, `genus_baseChange` |
| 4 | `LevelPullbackClass` | L | `𝒪(N·O)`, 0DNK ampleness, `Γ̃_n`-linearization + 023T descent, Künneth bridge | `Stacks.Zeta.divisorClass`, `isAmple_externalTensor`, `GaloisDescentData`, `degreeZeroKunnethLinearEquiv` |
| 5 | `GlueH0Mul` | XL as stated | **reformulate**: only used with `#Γ` invertible; replace by Galois descent + invariant sections (`finrank_famInv_eq_one`) | descent assets of #4 |
| 6 | `ThetaAlbanese` | XL | Albanese/rigidity for Jacobians; family `t_x^*L ⊗ L⁻¹` | Stacks Jacobian, Abel–Jacobi, seesaw, theta divisor files |
| 7 | `ThetaFrobStable` | XL | theorem of the square, `φ_L`, Lang | cube theorem (proved in Stacks) |
| 8 | `ThetaDichotomy` | XL | RR on abelian surfaces, `Θ² = 2` analysis | intersection numbers only |

Shared infrastructure worth building once: theorem of the square + dual abelian variety (5, 6, 7);
Galois descent of modules (4, 5); the `Stacks.Zeta` divisor API + canonical pencil (1, 2).

Workflow notes: compile single files with `nice -n 10 lake env lean F.lean`; write oleans with
`-o/-i` so later files import them; heavy `lake build` one target at a time with an RSS watchdog.

## Progress log

* **2026-11-25 — `Genus2HypUnique` proved.** Files:
  * `Arith/PoleBound.lean` (Mathlib + Stacks `PolynomialSubring`): for distinct proper valuation
    subrings `V ⊇ Ω, t` with `t` a nonunit, `Σ multiplicity Q_V (t) ≤ [F : Ω(t)]` via
    `V = B_{Q_V}` (`ValuationSubring.eq_of_le_of_ne_top`) and the fundamental identity
    `Ideal.sum_ramification_inertia_eq_finrank`.
  * `Arith/PoleBoundScheme.lean`: `ord_x(t) = multiplicity Q_{V_x} (t)` at a codimension-one point.
  * `Arith/PoleBoundCurve.lean`: `Σ_{P ∈ S} ord_P(t) ≤ [F : Ω(t)]` on a proper smooth curve.
  * `Arith/Genus2HypUniqueCurve.lean`: pole divisor `(f)_∞` of degree `≤ [F : Ω(f)]`; on a genus-2
    curve two functions of degree `≤ 2` generate the same subfield (no duality: `dim L(E) = 3` for
    `deg E = 4`, so `1, x, x', xx'` are dependent).
  * `Arith/Genus2HypUniqueProof.lean`: `Rigid.genus2HypUnique`.
  * Built two missing Stacks oleans by hand (`PolynomialSubring`, `ValuationCenter`,
    `PlaceTransport`) with `lake env lean -o`.

* **2026-11-25 — `Genus2HypNormal` proved** (`Arith/Genus2HypNormalCurve.lean`,
  `Rigid.genus2HypNormal`). With `D = (x)_∞`: integral elements have poles only on `supp D`;
  `y ∈ L(3D)` (`y x⁻³` is integral over the local ring at a pole, via `Polynomial.reflect`);
  `Φ_m : (P, Q) ↦ P(x) + Q(x) y` is injective of rank `2m − 1` into `L(mD)`; `deg D = 2`
  (`≤ 2` pole bound, `≠ 0, 1` by dimension); RR gives `dim L(mD) = 2m − 1`, so `Φ_m` is onto.
* `Rigid.genus2FrobDescent_of_model : Genus2FixedModel K → Genus2FrobDescent K`.
* **Frontier now 6 inputs** (`Frontier.deligneBound_of_frontier`, re-audited standard axioms):
  `GlueH0Mul`, `LevelPullbackClass`, `ThetaDichotomy`, `ThetaFrobStable`, `ThetaAlbanese`,
  `Genus2FixedModel`.

* **2026-11-25 — `Genus2FixedModel` proved ⇒ `Genus2FrobDescent K` unconditional**
  (`Rigid.genus2FixedModel`, `Rigid.genus2FrobDescent`).
  * `G2FixedModelAlg`: `K` algebraically closed in `K(x, y)` (`z = A + B y`, `y ∉ Ω(x)`,
    `RatFunc.transcendental_of_ne_C`); `trdeg K K(x)(y) = 1`; essentially finite type.
  * `G2FixedModelCurve`: normal model (Stacks 0BXN/0BY1 via `exists_curve_model`), smooth by
    regular + perfect, geometrically irreducible by Stacks 054Q.
  * `G2FixedModelBase`: `Spec K(X) → M_Ω` spreads out (Mathlib `RationalMap.ofFunctionField`,
    Stacks 0BXZ) to `φ : X → M_Ω`; dominant (the only point over `η_M` is generic: `M_Ω → M` is
    integral hence closed); `φ^♯` onto (image ⊇ `K(M)`, `Ω`); iso by
    `isIso_of_bijective_functionFieldMap`.
  * `G2FixedModelMain`: genus via `genus_baseChange` twice; generator tracking.
* **Frontier now 5 inputs**: `GlueH0Mul`, `LevelPullbackClass`, `ThetaDichotomy`,
  `ThetaFrobStable`, `ThetaAlbanese` — all abelian-variety theory.

* **2026-11-26 — frontier restated with 4 inputs**: `Frontier.deligneBound_of_frontier'`
  (standard axioms) from `LevelSectionDescent` + `ThetaDichotomy` + `ThetaFrobStable` +
  `ThetaAlbanese` (through `AmpleDescent.deligneBound_of_levelDescent'`). `GlueH0Mul` and
  `LevelPullbackClass` are no longer needed.

## Plan for `LevelSectionDescent` (Galois descent route)

* **LS1 (done, `Arith/LevelGalois.lean`)**: for `Q : TranslationQuotient (constJ H)`, the
  translation action `action Q : Hᵐᵒᵖ →* Aut (Over.mk q)`, `IsIso (galoisCoverComparison q _)`,
  `Etale q`. Stacks 0D1V (`nonempty_equivalence_galoisDescentData`) applies.
* **LS2**: from a Galois datum `(L, φ)` get `M` on `B` with `q^*M ≅ L` and
  `Γ(B, M) ≅ {s ∈ Γ(A, L) | φ-invariant}` (full faithfulness of
  `canonicalDescentFunctor ⋙ galoisDescentFunctor` applied to `𝒪`).
* **LS3**: `L = 𝒪(N·O) ⊠ 𝒪(N·O)'` with `φ` from the level structure `GraphLevel`; identify the
  invariant sections with `famInv` (dimension 1, `finrank_famInv_eq_one`). Needs: `𝒪(N·O)` with
  sections `rrSpace`, translation isos as multiplication by theta functions, Künneth in degree 0.
* **LS4 (iso done, `Arith/LevelGlue.lean`, `exists_iso_glue`)**: arbitrary `Glue` vs
  `TranslationQuotient` (unique iso under `A`); ampleness via 0DNK + 0B5V still to wire.
* **LS2 (core done, `Arith/LevelDescentSections.lean`)**: `descF` is an equivalence,
  `exists_descent`, `descF_obj_module` (`= f^*M` by `rfl`), `homEquiv`.
* Discovered gap for LS3: the Abel–Jacobi map `E_W → J_W` is only known to be bijective on
  `k̄`-points (`ajEquiv`); a scheme isomorphism (genus-1 Abel–Jacobi) is not in Stacks or the repo.

* **2026-11-26 — LS3 bridges B2, B3, B5 proved** (standard axioms):
  * B5 `KunnethSections` (degree-0 Künneth).
  * B2 `TransB2Ext.pullback_transE`: for `P ≠ 0`, `τ_P^* ∘ Ψ = Ψ ∘ trans W P` on `k̄(W)`, where
    `Ψ : k̄(W) ≃ k̄(E_W)` is the chart identification (`TransMain`). Proof: both sides have value
    `r(Z+P)` at every affine `Z` (`hasValAt_chart`, `hasValAt_of_hasVal`), identity principle on
    the Dedekind chart (`ChartIdentity`). Files: ValGeo, ChartValues, TransBridge, TransMain,
    ChartIdentity, TransAssembly, TransB2, TransB2Ext.
  * B3 `B3Main.map_rrSpace_eq`: `Ψ(rrSpace W N) = L(N·O)` (Stacks `Zeta.rrSpace`), `N ≥ 1`.
    Off-chart point is `O` (`OffChart`); `[k̄(W):k̄(x)] ≤ 2`, `[k̄(W):k̄(y)] ≤ 3` (`B3Degree`);
    `ord_O x ≥ −2`, `ord_O y ≥ −3` by the pole bound (`B3Poles`); `dim L(N·O) = N` by
    Riemann–Roch in genus one.
  * Simplification: `LevelSectionDescent` needs only `finrank Γ(M) = 1` (`famInv` has finrank 1).
  * Remaining LS3: B4 translation isos as multiplication by theta functions on
    `𝒪(N·O) ⊠ 𝒪(N·O')` (needs a concrete `𝒪(D) ⊆ k̄(E)` realisation; scalars matter for the
    cocycle), B6 descent datum from `GraphLevel`, B7 invariants ↔ `famInv`, B8 `J ↔ E_W` transport.

* **2026-11-26 — B4 on `E_W` proved** (standard axioms): `B4Ew.exists_thetaIso_Ew` — for
  `θ = (f, P)` in the algebraic theta group of `L(N·O)` (`N ≥ 2`, `P ≠ 0`) and an invertible
  `(L, s)` with `div s = N·O`, an isomorphism `Φ : L|_{τ_P} ≅ L` with
  `ρ(Φ(t|τ)) = Ψ(thetaAct θ (Ψ⁻¹ ρ(t)))`. Generic curve files: `B4Coord` (coordinates under module
  maps), `B4Hom` (multiplication by `f` via Stacks 0AY7), `B4Restrict` (coordinates of restricted
  sections), `B4Scale` (rescaled sections), `B4BPF` (genus one: `L(D)` determines `D`,
  `deg D ≥ 2`), `B4Line` (section with prescribed divisor), `B4Aut` (`D ∘ τ = D + div f` from
  preservation), `B4Iso` (theta isomorphism on a curve). Remaining: `P = 0`; product
  `A = J × J'` and the Galois cocycle in Stacks' `GaloisDescentData` (pullback form, use
  `restrictFunctorIsoPullback` and `hom_ext_of_genericStalk`); B6–B8.

* **2026-11-26 — B8 (J side) proved**: `B8J` (J_W is a smooth proper curve via `ι = aj⁻¹`;
  `t_{aj P} ≫ ι = ι ≫ τ_P`), `B8Iso` (Riemann–Roch spaces along curve isomorphisms),
  `B8JTheta.exists_thetaIso_J` (theta isomorphisms on `J_W` acting as `Ψ_J ∘ thetaAct θ ∘ Ψ_J⁻¹`,
  `Ψ_J = ι^♯ ∘ Ψ`, `D_J = (N·O) ∘ ι`). Cocycle plan: automorphisms of an invertible module on a
  proper geometrically integral scheme are scalars (Stacks
  `exists_eq_smul_id_of_isInvertible`), detected on nonzero global sections where the action is
  the algebraic `σ ⊗ σ'`, whose defects cancel by `GraphLevel`. Next: product `A = J ⊗ J'`,
  `translate (lift x x') = translate x ⊗ translate x'`, pullback of `pr₁^*L ⊗ pr₂^*L'` along it
  (Stacks `Tag01VSPullbackTensor`), descent datum, invariants ↔ `famInv`, ampleness.

* **2026-11-26 — B6 started** (standard axioms): `B6Prod.translate_lift_hom`
  (`translate (x, x') = translate x ⊗ translate x'`); `B6Datum.prodIso`
  (`(a ×_S b)^*(F ⊠ G) ≅ F ⊠ G` from `F|_a ≅ F`, `G|_b ≅ G`, via Stacks
  `pullbackLift_externalTensorProductIso` and Mathlib `restrictFunctorIsoPullback`);
  `B6RestrictPullback` (pure category theory: `eq_leftAdjointUniq`, `leftAdjointUniq_comp`,
  `leftAdjointCompIso_naturality`, and **K** `restrictFunctorIsoPullback_comp`: the comparison
  restrict ≅ pullback along `f ≫ g` factors through `leftAdjointCompIso` of the restriction
  adjunctions, the two comparisons, and `pullbackComp`). Note: proving `restrictFunctorComp =`
  `leftAdjointCompIso` concretely loops in `erw`; avoid `restrictFunctorComp`.
* **2026-11-26 — B6 coherence + multipliers proved**: `B6Compose.pullback_compose_eq` (theta
  composites in pullback form reduce to `restrictCompose = restrictFunctorComp ≫ (Φ₂)|τ₁ ≫ Φ₁`,
  via K); `B6Stalk` (`E_germ`, `E_natural`: generic-stalk identification along restriction sends
  germs to germs, natural in the module); `B6Mult` (`E_comp`: compatible with
  `restrictFunctorComp`; **`stalk_restrictCompose`**: if `Φᵢ` multiplies the generic value by `fᵢ`
  then `restrictCompose` multiplies it by `τ₁^♯ f₂ · f₁`). Next: expose the generic-stalk
  statement in `exists_thetaIso_J` (currently dropped), translations compose
  (`translate (x+y) = translate x ≫ translate y`, `restrictFunctorCongr`), curve cocycle up to
  the GraphLevel scalar via `hom_ext_of_genericStalk`; then `prodIso` composition law
  (`schemePullbackTensorIso_pullbackObjFactorIso`) and bilinearity, scalar cancellation.
* **2026-11-26 — curve cocycle proved**: `B6Curve.curve_compose_J` (for `θ₁, θ₂` with
  `P₁ ≠ 0`, theta isos with the generic-stalk property compose:
  `restrictCompose Φ₁ Φ₂ = restrictFunctorCongr ≫ Φ_{θ₁θ₂}`); supporting `B6Translate`
  (`translate (x*y) = translate x ≫ translate y`), `B6Mult.E_congr`, `E_symm_smul`,
  `B8JTheta.exists_thetaIso_J` now exposes the generic-stalk statement. Pitfall: `set` on these
  large terms loops in `whnf`; write terms explicitly. Next: GraphLevel scalars on each curve
  (`σ x σ y = σ (x+y) ι(c)` ⇒ `Φ_{σx σy} = ζ · Φ_{σ(x+y)}`), `prodIso` composition law and
  bilinearity, descent datum, invariants ↔ `famInv`, ampleness, LS4 glue.
* **2026-11-27 — product composition law proved**: `B6Coherence` (Mathlib-only: `assoc_app`,
  `formA/B/C`, `chainL_eq_chainR` structural coherence, `xFac` factor maps, `xFac_comp`);
  `B6ProdComp` (`prodHom` = 01CD comparison ≫ tensor of `xFac`s, the normal form of the product
  descent map; **`prodHom_comp`**: composite through `pullbackComp` = `prodHom` of the composites,
  via Stacks `TwistMultCompat.comparison_tensorSheafMap_nat` (built by hand) and
  `TwistMultTransport.comparison_pullbackComp_hom`, applied through the abstract `comp_shape`).
  Pitfall: spelling of `⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩` makes `simp`/`rw`
  fail ("not type-correct at implicit transparency"); restate Stacks lemmas in own spelling via
  `have h : … := lemma` and apply abstract lemmas with all arguments named. Next: scalars —
  `tmap (ζ • a) (ζ⁻¹ • b) = tmap a b`; descent datum `GaloisDescentData.Obj`; LS2 descent;
  invariants ↔ `famInv`; ampleness; LS4.
* **2026-11-27 — scalars proved** (standard axioms): `B6Scalar.tmap_smul_cancel` (sectionwise
  `a`, `b` with `ab = 1`), `B6Lin` (`modulesLinear_smul_val_app`, `tmap_smul_inv`,
  `pullback_map_smul` via `over_pullback_linear`, `xFac_smul`, **`prodHom_smul_inv`**:
  `prodHom (c•ψF) (c⁻¹•ψG) = prodHom ψF ψG`), `B6StalkScalar.stalkMapOfHom_baseSmul`,
  `B6Const.ΨJ_const` (`Ψ_J c` = germ of the base scalar), **`B6CurveScale.curve_scale_J`**
  (multiplier `Ψ_J(f·c)` ⇒ `Φ' = c • Φ`). With `thetaExt.ι a = (a, 0)`, GraphLevel `hc`/`hc'`
  give multipliers `σ(x+y)·c` and `σ'(..)·c⁻¹`, which cancel in `prodHom`.
* **2026-11-27 — P = 0 + points**: `TransB2All.pullback_transE_all` (B2 for every `P`, via
  `ajEquiv_zero`, `translate_one_hom`, `transE_zero`, `dffm_id`); the `P ≠ 0` hypotheses were
  removed from `B4Ew`, `B8JTheta` (`exists_thetaIso_J` now for every θ) and `B6Curve`
  (`tJ_ΨJ`, `curve_compose_J`); chain rebuilt. `B6Pt.pt_thetaFamily_p` (class of `g` = `aj g.right`),
  `B6Twist.translate_lift_fst/snd` (twist ≫ pr = pr ≫ translate). Next: the datum
  `GaloisDescentData.Obj` on `J ⊗ J'` (`φ_γ := (prodHom …)⁻¹` with curve theta isos for `σ x`,
  `σ' (v x)` converted by `pullbackForm`; cocycle from `prodHom_comp`, `pullback_compose_eq`,
  `curve_compose_J`, `curve_scale_J`, `prodHom_smul_inv`; right components add since
  `ι c = (c, 0)`).
* **2026-11-27 — generic-τ curve lemmas**: `B6Gen` (`exists_thetaIso_of_eq`, `ffe_ΨJ_of_eq`,
  `curve_compose_gen`, `curve_scale_gen` for any open immersion `τ` with `tJ (aj P) = τ`, via
  `subst`), `B6Pull` (`restrictFunctorCongr_refl_app`, `pullbackForm_congr`,
  **`curve_pull_compose`**: the curve cocycle in pullback form). Next: the datum on `J ⊗ J'`.
* **2026-11-27 — B6 DESCENT DATUM BUILT** (standard axioms): `B6Cocycle.prodHom_cocycle`
  (abstract: curve composites `c•ψ₃`, `c⁻¹•ψ'₃` ⇒ exact product cocycle), `B6CurveCocycle.
  curve_pull_cocycle` (`θ₁θ₂ = θ₃·(c,0)` ⇒ pullback-form cocycle with `c•`), `B6Family` (per-curve
  family `famτ/famΦ/famψ` from a lift `σ`, `fam_cocycle`), `B6Iso` (`isIso_prodHom`),
  `B6ProdFamily` (`xOf`, `twistG`, `prodG`, **`prodG_cocycle`** exact), **`B6Obj.descDatum :
  GaloisDescentData (Γ ℓ v n) Q.q.left (action Q)`** with module `L ⊠ L'`, `φ_γ = (prodG γ)⁻¹`.
  Next: LS2 `exists_descent` ⇒ `M` on `B`; `Γ(M) ≅` invariant sections; invariants ↔ `famInv`
  (finrank 1); invertibility + ampleness of `q^*M ≅ L ⊠ L'`; LS4 glue to arbitrary `Glue`.
* **2026-11-27 — B7 descent + ampleness** (standard axioms): `B7Descend.exists_descend_level`
  (invertible qcoh `N` on `Q.B` with `q^*N ≅ L ⊠ L'`, via Stacks
  `exists_isInvertible_pullback_iso_of_galoisDescentData`; `isInvertible_externalTensorProduct`),
  `B7Ample` (`deg_DJ`, `curveDegree_LD` = N via `divisorClass_sectionDivisor` +
  `picardDegree_divisorClass` + `picardDegreeFun_picardClass`; **`isAmple_LD`** via 0B5X
  `isAmple_of_invertibleCurveDegree_pos_of_isCurve` (built `DegreePositiveSection` olean by hand)
  and `AmpleBridge.isAmple_iff_isAmple`). Target is `GlueLevelPolarized` (≡ LevelSectionDescent,
  `DeuringG7LevelSect.levelSectionDescent_iff`). Remaining:
  (a) transport `N` to arbitrary `Glue G` via `LevelGlue.exists_iso_glue` (+ Q from
  `nonempty_translationQuotient` as in `exists_quotient_by_finite_subgroup`); invertibility by
  `isInvertible_pullback_ringCatSheaf`; ampleness of `L ⊠ L'` by `isAmple_externalTensor`
  (`externalTensor = externalTensorProduct` rfl, KunnethSections) then
  `isAmple_iff_isAmple_pullback_glue`; (b) **finrank Γ(M) = 1**: `famInv` = invariants of
  `x ↦ thetaRep(σx) ⊗ thetaRep(σ'x)` on `L(N·O) ⊗ L(N·O)'` (`levelRep`); need Γ(B,M) ≅ φ-invariant
  sections of `L ⊠ L'` (LS2 `homEquiv` from `𝒪`) and Künneth (`kunnethSectionsEquivOver`) +
  coordinates (`genericCoord`, `Ψ_J`, B3 `map_rrSpace_eq`) intertwining `prodG γ` with
  `thetaAct(σx) ⊗ thetaAct(σ'x)` (stalk multiplier `famΦ_spec` ⇒ coordinate formula, cf. the
  second conjunct of `exists_thetaIso_J`).
* **2026-11-27 — `B7Transport.principallyPolarized_of_iso`** (standard axioms; built Stacks
  `Modules/SectionsTransportAlongIso` olean): PP transports along `Over` isos, so it suffices to
  prove `PrincipallyPolarized` for the constructed `Q.B` (then `exists_iso_glue`). On `Q.B`:
  `N` invertible ✓ (B7Descend); ample: from `q^*N ≅ L ⊠ L'` ample (`isAmple_LD` ×2,
  `isAmple_externalTensor`, `isAmple_congr`) + finite surjective `Q.q` (as
  `isAmple_iff_isAmple_pullback_glue`); finrank Γ(N) = 1 = S1+K1+K2. S1 needs the explicit `φ` of
  `descF 𝒪_B` (Mathlib `Pseudofunctor.DescentData` canonical object, `galoisIso` =
  `pullbackId⁻¹ ≫ D.hom f (𝟙) σ`) vs the unit iso `𝒪_A ≅ q^*𝒪_B`; no Stacks lemma
  "Γ(Y,N) = Γ(X,f^*N)^G" exists — must be built.
* **2026-11-27 — `B7AmpleQ`** (standard axioms): `isAmple_extTensor` (`L ⊠ L'` ample, 0DNK) and
  **`isAmple_descended`** (descended `N` ample on `Q.B`, 0B5V). So for `PrincipallyPolarized Q.B`
  only **finrank Γ(Q.B, N) = 1** remains (S1+K1+K2 below); then `principallyPolarized_of_iso` +
  `exists_iso_glue` give `GlueLevelPolarized`, hence `LevelSectionDescent`.
* **2026-11-27 — K1/K2 proved** (standard axioms): `B7TwistLevel.GraphLevel.twist`;
  `B7CurveCoord.famΦ_coord`; `B7PullSec` (`pullTop`, `restrictFunctorIsoPullback_inv_pullTop`,
  `famT` = action of `ψ_x` on global sections, **`famT_coord`**: `coord(T_x t) = Ψ_J(θ_x)·τ_x^♯ coord t`);
  `B7Kunneth` (`mpu` = `modulesPullbackUnit` at ⊤, `pullbackCongr_hom_mpu`, `pullbackComp_hom_mpu`,
  `pullback_map_mpu`, `xFac_mpu`, `tmap_tensorSec`, **`prodHom_mpu`**: `prodHom` on
  `m^*(pr₁^*s ⊗ pr₂^*t)` is `pr₁^*(ψF(a^*s)) ⊗ pr₂^*(ψG(b^*t))`). Next: K3 coordinates
  `Γ(L) ≃ L(N·O)` (B4 `genericCoord`, B3 `map_rrSpace_eq`, B8 transport) intertwining `famT` with
  `thetaRep`; Künneth (`kunnethSectionsMap_tmul_eq`); then S1 (twisted invariants).
* **2026-11-27 — K3 proved**: `B7Coords` (`ΨJA` k̄-algebra iso, `map_rrSpace_eq_J`:
  `Ψ_J(L(N·O)) = L(D_J)`, `coordRR : Γ(J,L) ≃ₗ L(N·O)` from `coordLinear`/`range_coordLinear`,
  `ΨJ_coordRR`), `B7Intertwine.coordRR_famT` (**`coordRR (T_x t) = thetaRep (σ x) (coordRR t)`**).
  Next: K4 Künneth (`kunnethSectionsEquivOver`, `kunnethSectionsMap_tmul_eq` + `prodHom_mpu` ⇒
  `T_γ` ≅ `levelRep x`), then S1.
* **2026-11-27 — K4 proved**: `B7K4` (`ktensor`, `Tγ`, `Tγ_ktensor`), `B7K4b` (`coordG`,
  `prodOver`, **`Φsec : Γ(J×J', L⊠L') ≃ₗ L(N·O) ⊗ L(N·O)'`** = Künneth⁻¹ ≫ coords, `Φsec_ktensor`,
  `Tγ_add/zero`, **`Φsec_Tγ`: `Φsec (T_γ s) = thetaLevelRep L (xOf γ) (Φsec s)`**). Only S1 left:
  `Γ(Q.B, N) ≃ₗ {s | ∀γ, c_γ T_γ s = s}` (c a character), then `Φsec` + `GraphLevel.twist` +
  `finrank_famInv_eq_one` ⇒ finrank 1. Tool: Stacks `DerivedGlobalSectionsHomUnit.
  bijective_globalSectionsOverOne_comp` (Hom(𝒪,M) ≃ Γ(M); unbuilt).
* **2026-11-28 — ★ `LevelSectionDescent` PROVED ★** (standard axioms only):
  `B7Final.levelSectionDescent_proved : LevelSectionDescent K` via `glueLevelPolarized`
  (`principallyPolarized_Q` on the constructed `Q.B`: N invertible by fpqc, ample by
  `isAmple_descended`, `h⁰ = 1` by `B7Range.finrank_descended`; transported to any `Glue` by
  `exists_iso_glue` + `principallyPolarized_of_iso`). Pitfall: kernel deterministic timeouts when a
  single proof mixes the spellings `Γ((descDatum …).module, ⊤)` / `Γ(externalTensorProduct …, ⊤)`;
  fixed by splitting into small lemmas (`mp_inv`, `mp_e`, `mp_x`). Frontier now = the 3 Θ Props.
* **2026-11-27 — S1 proved (generic)**: `B7S1a` (`pullbackId_hom/inv_mpu`, `mapComp'_inv/hom_mpu`,
  `galoisMapComp'_hom_app'`, `chain_mpu`, **`canonical_φ_mpu`**: canonical `φ_σ (f^*t) = σ^*(f^*t)`),
  `B7S1b` (P0 `eval_one_bijective`, P2 `eval_pullUnit_bijective`), `B7S1c` (`Ψ s := ε(f^*s)`,
  **`Ψ_invariant`, `Ψ_injective`, `Ψ_surjective`** onto `{t | ∀σ, φ_σ t = σ^* t}`). Remaining for
  LevelSectionDescent: k̄-linearity of `Ψ` (mpu semilinear along `f.appTop`, base compat), range of
  `Ψ` = `Φsec⁻¹ famInv` (`Φsec_Tγ`, `xOf` surjective), finrank 1; invertibility + ampleness of
  `N.obj` (fpqc, `isAmple_descended`); `PrincipallyPolarized Q.B`; Glue transport
  (`exists_iso_glue`, `principallyPolarized_of_iso`); `levelSectionDescent_of_glueLevelPolarized`.
* **S1 — exact route (no twist needed).** Canonical `galoisIso (descF 𝒪_B) σ` =
  `pullbackId⁻¹ ≫ (mapComp' f 𝟙 f).inv ≫ (mapComp' f σ f).hom` (Mathlib `DescentData.ofObj`;
  Stacks `galoisMapComp'_inv_app`, `galoisMapComp'_id_hom_app`), which on `mpu q 1` is
  `mpu σ (mpu q 1)` (`pullbackComp_hom_mpu`, `pullbackCongr_hom_mpu`, `modulesPullbackUnit_
  pullbackComp_inv`, + P1: `pullbackId.inv` on `mpu`). Map `Ψ : Γ(B,N) → Γ(A, L⊠L')`,
  `s ↦ ε(mpu q s)` (`ε : q^*N ≅ L⊠L'` from the GDD iso `descF N ≅ descDatum`, so re-derive
  `exists_descend_level` via LS2 `exists_descent` + fpqc invertibility): injective, image =
  `{s | ∀γ, T_γ s = s}` via P2: `Hom(q^*𝒪_B, F) ≃ Γ(A,F)`, `h ↦ h(mpu q 1)` (adjunction +
  `bijective_globalSectionsOverOne_comp`). `Φsec` maps the image onto `famInv` (every
  `x = xOf ⟨grHom x⟩`). k̄-linearity of `Ψ` from `q` over `Spec k̄`.
* **S1 shortcut (character trick).** Avoid computing `φ` of `descF 𝒪_B`: with `e := u(1)` a
  generator of `Γ(A, q^*𝒪_B) ≅ k̄`, `φ^𝒪_σ(e) = g_σ · pullbackSection_σ(e)` for scalars
  `g_σ ∈ k̄^×` (Γ(σ^* q^*𝒪) is 1-dim since `A` is proper geometrically integral), and the
  Galois cocycle forces `g` to be a character of `Γ_n`. So `Γ(B,N) ≅ Hom_GDD(descF 𝒪, descDatum)`
  (LS2 `homEquiv` + `bijective_globalSectionsOverOne_comp`) ≅ `{s ∈ Γ(A, L⊠L') | ∀σ,
  g_σ T_σ s = s}`. Under Künneth+coordinates `T_σ ↦ thetaAct(σx) ⊗ thetaAct(σ'x)`; the twist `g`
  is absorbed by the modified GraphLevel `σ x ↦ σ x · ι(g x)` (same defect `c`, since `g` is a
  homomorphism and `ι` central), whose `famInv` has finrank 1 by `finrank_famInv_eq_one`. Needs:
  (i) Γ of `σ^*𝒪_A`-like modules 1-dim / pullbackSection of a generator ≠ 0; (ii) naturality of
  `pullbackSection`; (iii) K1; (iv) K2; (v) modified GraphLevel; (vi) S1 bijection.
* **Sections route (B7, next).** Tools: `Scheme.Modules.pullbackSection g M U V h s`;
  `SectionRingProjTheta/TwistRemark.schemePullbackTensorIso_inv_pullbackSection` (01CD on pure
  tensors of pulled-back sections; file unbuilt); `toTensorSheafSection`; `KunnethSections.
  kunnethSectionsMap_tmul`; `Modules/SectionsTransportAlongIso` (Γ along isos, for moving `N` from
  `Q.B` to `G.B`); `AmpleBridge/BaseChange.isAmple_pullbackModule_of_isIso`;
  `RelativeVeryAmple.isAmple_congr`; `DeuringG7Prod.isAbelianVariety_tensor`; `finite_Γ`.
  Plan: `T_γ s := (prodG γ).app ⊤ (pullbackSection (twistG γ) s)`; K1: `T_γ κ(a⊗b) =
  κ(T_x a ⊗ T'_x b)`; K2 (curve): `genericCoord (T_x a) = Ψ_J(thetaAct(σx)(Ψ_J⁻¹ coord a))` from
  `famΦ_spec`; K3: `Γ(Q.B, N) ≅ {s | ∀γ, T_γ s = s}` (LS2 `homEquiv` with `𝒪`); then invariants
  ≅ `famInv` ⇒ finrank 1; then PrincipallyPolarized `Q.B`, transport to `G.B`.
* **Scalar cancellation — route.** GraphLevel gives `σx σy = σ(x+y) ι(c)`, so on `J` the
  composite theta iso is `Φ_{σ(x+y)} ≫ μ_ζ` and on `J'` it is `Φ'_{σ'(..)} ≫ μ'_{ζ⁻¹}` (any
  endomorphisms with generic multipliers `ζ`, `ζ⁻¹`; unique by `hom_ext_of_genericStalk`). Need
  `tmap (x ≫ ζ•𝟙) (y ≫ ζ⁻¹•𝟙) = tmap x y`. Stacks tools: `modulesLinear R X` (Over-scheme linear
  structure), `over_pullback_linear`, `IntegralTransformQcoh.tensorLeft_linear` (built),
  `CoherentModuleFunctors/EquivalenceOverBase.tensorRight_linear` (unbuilt),
  `Modules/DerivedSheafHomothetyScalars.sheafTensor_map_smul_id_app` (`(a•𝟙) ⊗ N = a•𝟙`).
* **`prodIso` composition law — route.** Use Stacks
  `FundamentalGroup/PullbackMultiplicationLaws.lean`: `schemePullbackTensorIso_pullbackObjFactorIso`
  (pseudofunctoriality of the 01CD comparison), `schemePullbackTensorIso_naturality`, and
  `TensorSheafSpellingIso/Strict.tensorSheafMap_eq_tensorHom` (sheaf tensor map = monoidal ⊗ₘ).
  `pullbackLift_externalTensorProductIso = schemePullbackTensorIso ≪≫ tensorSheafMapIso
  (pullbackCompCongrIso …) (pullbackCompCongrIso …)`; bridge `pullbackCompCongrIso` (ExternalTensorPullback)
  with `pullbackObjFactorIso` (FormalGeometry/CompletionFullyFaithful/TowerHoms, `= pullbackFactorIso.app`).
  Alternative (rejected for now): treat `A` as one normal variety and use 0AY7 directly; needs
  `ord` along the projections (`Stacks.Chow.ord_dominantFunctionFieldMap_of_flat`, requires
  reduced fibres at generic points).
* **Cocycle plan (refined).** Descent datum `φ_γ` for `γ = (x, v x)`, `x ≠ 0`: `prodIso` of the
  curve theta isos for `σ(x)` and `σ'(v x)` (GraphLevel), transported along
  `twist γ = translate x ⊗ translate x'` (B6Prod, `tensorHom_left`); `φ_1` = identity. Cocycle:
  (i) curve level, `Φ_{σx} ∘ t_x^*Φ_{σy} = c(x,y) · Φ_{σ(x+y)}` by `hom_ext_of_genericStalk`
  and generic-stalk multipliers (B4Restrict, `genericStalkRestrictAddEquiv_smul`), with K for the
  composite; (ii) `prodIso` is compatible with composition (Stacks
  `schemePullbackTensorIso_pullbackObjFactorIso`, `schemePullbackTensorIso_naturality`) and
  bilinear in scalars, so the defects `c` and `−c` (GraphLevel `hc`, `hc'`) cancel. Then:
  `exists_descent` (LS2) ⇒ `M`; `Γ(M) ≅` invariants (`homEquiv` with `𝒪`); invariants ↔ `famInv`
  via Künneth (B5) + coordinates (B4/B8); ampleness of `L ⊠ L'` (Stacks
  `AmpleExternalTensorProduct`); LS4 `exists_iso_glue` to an arbitrary `Glue`.

## Θ-stack: concrete route via the descended polarization (2026-11-28)

`DeligneBound` now reduces to the three Θ Props (`DeligneFrontierTheta.deligneBound_of_theta`).
They are stated for arbitrary principally polarized `B`; their only consumer is
`ThetaJ.thetaJacobianModel_of_gaps`, applied to `B = (G n).B`. Plan: restate them for the level
quotients with the *constructed* polarization `N` (B7: `q^*N ≅ L ⊠ L'`, `Γ(N) ≅ famInv`), so:
* **Θ_B** := `Z(s_N)` for the unique section; `q^{-1}Θ_B = Z(s)` with `s` the `Γ̃`-invariant section of
  `L ⊠ L'`, explicitly `Σ` over the level orbit of `θ`-translates of `f ⊗ f'` (Mumford's theta).
* **FrobStable**: `ψ_A` (= `ψ_J × ψ_J'`) preserves `Γ_n` (`hv`) and `ψ_A^*(L ⊠ L') ≅ L ⊠ L'`
  (`𝒪(N·O)` is Frobenius-stable, `O` rational); the transported descent datum is the one of the
  level structure `σ^ψ`; two level structures over the same graph differ by conjugation by a
  theta-group element over some `y ∈ A`, so `ψ_B^*N ≅ t_{q y}^*N` and `ψ⁻¹Θ = Θ + q y`; Lang on
  `B(k̄)` from Lang on `E, E'` (π − 1 an isogeny) gives the stable translate.
* **Dichotomy/Albanese**: still need `Θ² = 2`, smoothness/genus 2 of irreducible Θ, product case,
  and `B ≅ Jac Θ` — the expensive part (see design study below).
Progress: **`C1LevelDiff.GraphLevel.exists_conj` proved** (any two level structures over the same
graph: `σ₂ = σ₁(y)·σ₁·σ₁(y)⁻¹·ι(b)`, `σ₂' = σ₁'·ι(−b)`; uses `C1CharCount.card_addHom_units_le`,
Dedekind–Artin). Also **`C1LevelDiff.GraphLevel.exists_diff` proved** (two level structures over the same
graph differ by central `a`, `a'` with `a + a'` additive). **LSDTw plan + progress (11-28):** route = (1)+(2)+(3)+(4a) DONE (C4FrobRR `φK_mem_rrSpace`; C4FrobAmb `frobAmb`, `frobAmb_mem_thetaGroup`, `φK_bijective`): C4Frob `frobK`; C4FrobTrans `frobK_trans` (φ∘τ_P = τ_{σP}∘φ). (1) Frobenius `frobK` on `K̄(E)` [C4Frob: `frobR`,
`frobK`, fixes x,y, acts on constants — DONE]; (2) `frobK ∘ τ_P = τ_{σP} ∘ frobK` (point map along
the K-algebra hom; via `W₀⁄K̄⁄Kf = W₀⁄Kf`); (3) `frobK(rrSpace N) = rrSpace N`; (4) Frobenius on
theta groups + transported GraphLevel `L^ψ` (uses `hv`) — (4a) DONE; (4b) **DONE** — C4FrobLevel: `thetaFamily_p_frobTheta` (p ∘ frob = torAct π ∘ p), `torFrob` (torAct π bijective on J[N]), **`levelFrob`** (the Frobenius-transported GraphLevel `L^F`, `levelFrob_σ`). Earlier pieces: `C4FrobPt.fvpEquivPoint_comp` DONE (precomposing a `K̄`-point with `Spec σ` = `Point.map σ`); DONE C4FrobTheta (`frobTheta`, `frobTheta_right`, `frobTheta_scalar`), C1LevelMap (`GraphLevel.map`, generic transport); DONE C4FrobAJ: `curvePtFvp_geomFrob`, `curvePtFvp_surjective`, **`aj_frob`** (`e(σP) = e(P) ≫ π`); next: `p(frob g) = torAct π (p g)`;
needs the missing bridge `fvpEquivPoint (curvePtFvp (z ≫ geomFrobO)) = σPt (fvpEquivPoint (curvePtFvp z))`
(scheme points of `Ew` vs Mathlib points under Frobenius; none in repo), then `aj_comp_π`; (5′) ALTERNATIVE to (5) (avoids Frobenius on data): (A) ψ_A^*(L⊠L') ≅ L⊠L' and q ≫ ψ_B = ψ_A ≫ q ⇒
ψ_B^*N descends L⊠L' with some datum D'; (B) Aut(L⊠L') = k̄^× (h⁰(𝒪_A)=1) ⇒ D' = χ·D(L) for a
character χ of Γ; (C) χ·D(L) = D(L_χ), L_χ = (σ·ι(χ), σ') [`famψ_scale`]; then (6)/(7).
Blockers found 11-28 for (5′): **(A) DONE** (C8FrobLine `twist_fix_eJ`, `exists_iso_LD_of_fix`: ψ_J^*𝒪(N·O) ≅ 𝒪(N·O) via B4 `exists_thetaIso` with f=1). Was: needs `ψ_J^*LD.L ≅ LD.L` for the *semilinear* ψ_J (B4 divisor
machinery is over k̄; needs a semilinear `sectionDivisor` transport); (C) DONE: `C1LevelMap.GraphLevel.twistChar`, `C5Scale.prodG_twistChar` (character twist scales prodG by χ). Was: needs linearity
`tmap (c•x) y = c • tmap x y` of the sheafified tensor (only the cancellation `c, c⁻¹` exists,
B6Scalar); (B) `C7InvEnd.exists_eq_smul_id_of_isInvertible` VENDORED+compiled (Stacks file blocked by broken upstream `FinitePresentation/Colimit`); + `C7H0.isIso_ΓSpecIso_inv_appTop` (h⁰(𝒪)=1 for integral universally closed over k̄) — **(B) DONE: `C7EndP.endP_scalar`** (End(L⊠L') = K̄).
DONE (11-28): `C6TensorLin.tmap_smul_left`, **`prodHom_smul_left`** (tensor / product-descent-map linearity, std axioms) — reduced via
`sheafificationAdjunction.homEquiv` injectivity + `tensorObj_hom_ext` + unit naturality (`h1`,`h2`)
to a pointwise identity; last step blocked by instance mismatch (`Module` on `(tensorObj A.val B.val).obj U` over the
`ringSheaf ⟨presheaf, IsSheaf⟩` spelling is not found; `TensorProduct.mk` composites fail). DONE generic `C6TensorLin.tensorHom_app_smul`; remaining: the scheme goal's tensorObj ring is
`ringSheaf ⟨presheaf, IsSheaf⟩`-spelled while `key` elaborates over `sheafToPresheaf.obj (pullback p q).sheaf` — pass
`(R := …)` explicitly matching the goal. Earlier idea: state the lemma at the
`PresheafOfModules.tensorHom` level first over a *generic* ring presheaf `R` (no Scheme spellings), then specialise. Old note: spelling mismatch between `TS p q A B` and
`sheafification.obj (tensorObj …)` when applying the helper `hs` — supply `F`, `z` explicitly.
**(D)/(G) route (11-28):** G0 DONE `C9Transport.transportData/transportIso`; G2 DONE
`C9Compare.exists_scalar_ratio` + `scalar_ratio_mul` (two data on an invertible module differ by a
character). G1 DONE `C9Pull.pullSquareIso` (+ `descF(N).module = q^*N` is rfl). G3 REVISED (no character computation):
for `g₀ = σ(y)`, the *conjugated* level `L^{g₀} = (g₀σg₀⁻¹, σ')` has
`D(L^{g₀})_g = Θ ∘ t_{(y,0)}^*D(L)_g ∘ (t_g^*Θ)⁻¹` with `Θ = prodHom(famψ(g₀), id)` — a 3-factor
analogue of `prodG_cocycle` via `curve_compose_gen`/`curve_pull_compose` + `prodHom_comp`; then
`exists_conj` + `prodG_antidiag` identify any `L_χ` with an antidiagonal shift of some `L^{g₀}`.
G3(i) DONE (std axioms): `C10Comm.curve_comm`, `fam_comm`; `C10ProdComm.prodHom_comm`;
**`C10Intertwine.prodHom_intertwine`** (t_{(y,0)} intertwines prodG(L) and prodG(L.conj σ(y)) via Θ_y).
(★)(b) DONE: `C11PullGalois.galoisIso_pullD_hom` — Galois isos of the Mathlib `pullFunctor` datum along an
equivariant square = `pid⁻¹ ≫ mapComp(τ,𝟙)⁻¹ ≫ mapComp'(𝟙,τ) ≫ τ^*(D.hom f 𝟙 t_σ) ≫ mapComp'(t_σ,τ)⁻¹ ≫ mapComp(τ,t_σ)`
(via `D.pullHom_hom`). NEXT (★)(c): unit coherence `A := pid⁻¹ ≫ mapComp(τ,𝟙)⁻¹ ≫ mapComp'(𝟙,τ) ≫ τ^*pid = 𝟙`
(Mathlib `mapComp'_comp_id`/`mapComp'_id_comp`, strict LocallyDiscrete); then `galoisIso_comm` for
`toDescentDataCompPullFunctorIso`, + ε + `prodHom_intertwine` ⇒ Galois iso `descF(t_B^*N) ≅ D(L.conj σ(y))`.
**(★) DONE (11-29, std axioms)**: `C12Unit.unitA_pure`, `galoisIso_pullD_hom'` (galoisIso(pull D) σ = τ^*(galoisIso D σ) ≫ pullbackComp(τ,t) ≫ congr ≫ pullbackComp(t,τ)⁻¹);
`C13Star.pure_core`, **`C13Star.descF_pull_iso`**: for `τX ≫ f = f ≫ τY`, `τX` commuting with all twists, `ε : descF N ≅ E`,
`Θ : τX^*E.module ≅ E'.module` with the intertwining `hΘ` (exactly the shape of `prodHom_intertwine`) ⇒
`Nonempty (descF (pullbackQcoh τY N) ≅ E')`. NEXT: instantiate E = descDatum L, E' = descDatum (L.conj σ(y)),
τX = transPair y 0, Θ = Θy (needs IsIso), τY = translation on B; then G4 assembly.
**(★) for translation DONE (11-29, std axioms): `C14Trans.descF_translate`** — `descF(t_{q(y,0)}^*N) ≅ descDatum(L.conj σ(y))`
from `ε : descF N ≅ descDatum L`. **★★ LevelSectionDescentTw PROVED (11-29, std axioms): `C19Final.levelSectionDescentTw_proved`** via
C15Pull (`pullDatum`, `exists_Ξ`), C16Char (`exists_char_family`, `exists_twistChar_eq`), C17Conj
(`exists_conj_descDatum`), C18TwistQ (`twist_iso_translate`, needs maxHeartbeats 30M: elaborator unfolds
`pullback.cone` ~12k times reconciling pullback vs ⊗ spellings), C19Final (twist uniqueness + transport along
`e : Q.B ≅ G.B`). Deligne now reduces to `ThetaDichotomyΨ` + `ThetaAlbanese` only (C3FrobStable.deligneBound_of_three).
Swarm decomposition 11-29 (workflow theta-swarm): Dichotomy needs restatement carrying `f^*L ≅ M ⊠ M'`, rank N², dual
isogeny g (else L·L=2 unreachable); Albanese ~20 leaves, hardest = K(J) = K(X×X)^{S₂} (absent, ~1.2k lines).
Compiles MUST go through `scripts/leanlock.sh` (one Lean at a time).
KERNEL PITFALL #2 (cost ~2 days of bisection): when instantiating a generic lemma, the
kernel blows up (timeout even at 8M heartbeats, 23 GB) if dependent positions (pullbackComp/pullbackCongr implicit args)
contain (a) beta-redexes `(fun g => …) σ` or (b) the same morphism typed once on `pullback S.J.hom S₁.J.hom` and once on
`(S.J ⊗ S₁.J).left`, or (c) `(descDatum …).module` vs `externalTensorProduct …`. Each alone in a small lemma is cheap.
FIX PATTERN (`descF_pull_iso_X`/`_QX`): generic lemma takes the scheme `X'` (hX : X = X'), modules `M` (HEq), φ-facts (HEq),
twist family `t` (ht with eqToHom) as parameters and `subst`s them; concrete call passes PARTIAL APPLICATIONS
(`twistG S S₁ v n`, `transPair_twistG_comm v n y`, `prodG … L …`), never lambdas, so instantiation is syntactic.
KERNEL PITFALL: never pass `translate_comm_left _ _` where a `famτ … ≫ famτ … = …` proof is expected —
the raw `(G6.translate _).hom.left` spelling leaks into `pullbackCongr` types and the kernel times out
(hours, 14 GB). Use `famτ`-typed lemmas (`famτ_comm₀/₁`, `transPair_twistG_comm`). `C10ProdComm.prodHom_comm` DONE (product lift). NEXT: instantiate for Θ=prodHom(t_{(y,0)}, famψ g₀, id) vs prodG (needs identity factor map on J' via pullbackId), then coherence (ii). G4 assembly: τ=ψ via G2 ⇒ χ ⇒ (C) `prodG_twistChar` ⇒ L_χ ⇒ G3 ⇒ t^*N; plus descF full faithfulness.
**(E) DONE** C5Scale: `famψ_scale`, **`prodG_antidiag`** (antidiagonal shifts don't change prodG).
(5) `ψ_A^*(descDatum L) ≅ descDatum L^F`
(B6 machinery, coordinates via `famT_coord`); (6) conjugate level ⇒ datum twisted by `t_y`
(`C1LevelDiff.exists_conj`, antidiagonal shift acts trivially); (7) full faithfulness of descent ⇒
`ψ_B^*N ≅ t_{q y}^*N`; (8) twist uniqueness (π epi) for "every twist".
**★ ThetaFrobStableΨ PROVED (11-28)** — `C3FrobStable.thetaFrobStableΨ`, std axioms; and
`C3FrobStable.deligneBound_of_three`: Deligne's bound from `LevelSectionDescentTw` +
`ThetaDichotomyΨ` + `ThetaAlbanese` (std axioms). Lang on `B_n`: `C3LangB.lang_πB`.
**FrobStableΨ progress (11-28):** `C3ZeroTwist.comap_zeroScheme_eq_of_iso` PROVED (std axioms):
`h⁰(L)=1`, `ψ^*L ≅ c^*L` (ψ, c isos) ⇒ `Z(t).comap ψ = Z(t).comap c`, via Stacks 0B6Y
`Stacks.Divisors.zeroScheme_pullback`, `C3ZeroIso` (iso/unit invariance), `pgs_injective`. Left
for FrobStableΨ — DONE pieces (std axioms): (i) `C3StableSub.exists_restrict_iso`; (ii)
`C3TwistTransl.translate_comp_twist` (`t_{cπ} ≫ ψ = ψ ≫ t_c`); (iii) `C3Lang.exists_lang`
(quadratic relation ⇒ `y ↦ π(y)·y⁻¹` onto). Remaining: assembly + quadratic relation for `π_B`
(from `JacSite.frob_quadratic` via `comp_endPolyEval_quadratic_hom` and epi `q`). Old list: (i) build `Ψ : Θ' → Θ'` from comap equality (`IdealSheafData.subschemeMap`);
(ii) ψ semilinear-commutes with translations (`t_b ≫ ψ = ψ ≫ t_{ψ(b)}`); (iii) Lang on `Pt B`.
**Ψ-interface DONE (11-28), twisted form:** `C2ThetaPsi.deligneBound_of_thetaΨ` (std axioms): Deligne's bound from
`LevelSectionDescentTw` (`PrincipallyPolarizedTw`: `ψ^*L ≅ t_c^*L` ∀ twists ψ — NOT `π^*L ≅ t^*L^q`,
which would need Pic⁰/theorem of the square to reach Θ) + `ThetaDichotomyΨ` + `ThetaFrobStableΨ` + `ThetaAlbanese` (via
`C2Psi.deligneBound_of_Ψ`, `C2PsiFin.principalFinitenessΨ_of_thetaJacobianModelΨ`,
`thetaJacobianModelΨ_of_gaps`). Remaining 4 Props: LSDΨ (B7 + Frobenius compat), DichotomyΨ
(Θ²=2, genus 2, product case; must output a theta curve of a Frobenius-stable L — take L itself),
FrobStableΨ (zero schemes under π^* + Lang; no NS needed), Albanese.
**Interface finding (11-28):** the Θ Props take an *arbitrary* principal polarization, but the
level route only controls the descended `N`. A Frobenius-compatible variant already exists:
`LevelDescent.PrincipallyPolarizedΨ` (`π_B^*L ≅ t_y^*(L^{⊗q})`), `LevelSectionDescentΨ`,
`ThetaLevelDescentΨ`, `thetaDescentFiniteness_of_splitΨ` — but it is downgraded to plain
`PrincipallyPolarized` before `PrincipalFiniteness`. Plan: thread `PrincipallyPolarizedΨ` through
`PrincipalFiniteness`/`ThetaJacobianModel` (new `…Ψ` variants), restate `ThetaDichotomyΨ`
(theta curve *of the given L*) and `ThetaFrobStableΨ` (uses `π_B^*L ≅ t_y^*L^q`; no NS theory
needed), and prove `LevelSectionDescentΨ` from B7 + C1 (`ψ_A^*(L⊠L') ≅ L⊠L'`, conjugate level).
Needed algebra: (a) any two `GraphLevel`s over the same `u` differ by a "character twist" +
inner conjugation (finite Heisenberg group theory, `DeuringG7LevelDescentRep`); (b) descent data of
conjugate level structures differ by translation (B6 machinery with `θ` over `y`).

## Θ-stack design study (2026-11-26, read-only survey)

Verdict: no cheap proof of the three Θ Props as stated; total ≈ 16–28k lines. Recommended:

1. **Restate interfaces** (0.3–0.6k): specialise the Θ Props to the level quotients `(G n).B` and
   the descended `L`, recording `q_n^*L ≅ 𝒪(N·O) ⊠ 𝒪(N·O')` and the twist form `ψ^*L ≅ t_y^*L`
   in `LevelSectionDescentΨ`.
2. **ThetaFrobStable** (1.7–3k): ψ respects the group law; `ψ⁻¹Θ = Θ − y` (h⁰ = 1); Lang via
   `(π−1)(π−(t−1)) = −[q+1−t]` and `exists_zpow_eq_point`; build the translate.
3. **ThetaAlbanese** (5–9k): `φ_X : B → J_X` via classifyingMap of the Mumford class; hom by
   rigidity; Frobenius compatibility; degree one via Albanese (Hilb^n / Abel bundle) — riskiest.
4. **ThetaDichotomy** (9–15k on the concrete route): `L² = 2` via `q^*L` and Tag 0BET;
   `p_a(Θ) = 2` through `q`; component case split; genus-1/genus-0 exclusions (rigidity,
   `ℙ¹ → B` constant); reducible ⇒ product.

Library absences (verified): dual abelian variety, Albanese, theorem of the square, RR/vanishing on
abelian varieties, NS/Rosati, Lang's theorem, `ℙ¹ → A` constant.
Library assets: intersection numbers on surfaces (0BEU/0BES/0BET, χ-formula), Künneth, curve RR,
cube theorem, `[n]^*`, Jacobian + classifyingMap + seesaw + theta family, Abel bundle,
genus-1 Abel–Jacobi iso (`Abel.isIso_abelJacobi_of_genus_eq_one`).

## Completion log (2026-11-29 → 2026-12-01)

* Θ-stack split into 47 leaves (docs/THETA_DECOMPOSITION.json): 20 Albanese, 27 Dichotomy.
  Each was built by one agent and checked by a second adversarial agent, which re-ran
  `#print axioms` through `scripts/leanlock.sh`.
* Albanese A10, the difference-map divisor, was the hardest leaf. The JSON spec had a coordinate
  error, and the convention was changed to `D(a,b) = ι b · u(a)⁻¹`. The fibre degree
  `deg(−ι)^*L₀ = 2` comes from the `[2]`-pullback trick (`[2]^*L ≅ L³ ⊗ [-1]^*L`, `deg[2] = 16`,
  so `L·[-1]^*L = L²`). Generic nonvanishing holds because otherwise `X` becomes a 1-dimensional
  group scheme, which forces `deg Ω_X = 0`, contradicting `2g − 2 = 2`.
* Stacks needed one local, elaboration-only patch (docs/stacks_patches). Several upstream modules
  were vendored when their imports did not build under this Mathlib (C7InvEnd, TAlbR4_DiffDeg,
  and `curveFibreDegree_baseObj_eq` in TAlbR9_A10g1).
* Final assembly: `TFinal_Deligne.lean`. Verification record:
  docs/verification/deligne_2026_12_01.json.
