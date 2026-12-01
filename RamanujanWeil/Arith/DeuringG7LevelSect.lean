import RamanujanWeil.Arith.DeuringG7AmpleDescent

/-!
# A3-ord, G7: `LevelSectionDescent` reduced to principal polarization, then to `h⁰`-multiplicativity

`docs/ARITH_DEURING_G7_LEVELSECT.md`. Two findings about the named Prop `LevelSectionDescent K`
of `DeuringG7LevelDescent`, both proved here.

**1. The module/function-field bridge is pure dimension.** The level invariants
`famInv h h' v n L = (L(N·O) ⊗ L(N·O)')^{Γ̃_n}` are one-dimensional (`finrank_famInv_eq_one`).
So `Γ(B_n, M) ≃ₗ famInv` holds as soon as `h⁰(M) = 1`, with *no* compatibility between `M` and
the theta groups. And `q^* M` is invertible (`Stacks.InvertiblePullback.isInvertibleModule_pullback`)
and ample (Stacks 0B5V forward) as soon as `M` is. Hence (`levelSectionDescent_iff`)

  `LevelSectionDescent K ↔ GlueLevelPolarized K`,

where `GlueLevelPolarized K` says only: every G6 quotient `B_n = (J × J')/Γ_n` (with a level
structure over `graph(v_n)` present) is `PrincipallyPolarized`. The equivariant Künneth
identification `H⁰(J × J', L ⊠ L') ≅ L(N·O) ⊗ L(N·O)'` (item (e) of the old breakdown) and the
module-level `RRStabilizerBridge` (item (b), for the *sections*) are not needed.

**2. `h⁰(M) = 1` from one general lemma.** `GlueH0Mul` (curve-free, named): for a G6 quotient
`q : A → B` by `Γ` over `k = k̄` and an ample invertible `M` on `B`,
`h⁰(A, q^* M) = #Γ · h⁰(B, M)`. (Mumford §12/§16: `q` is a `Γ`-torsor, `χ(q^*M) = deg q · χ(M)`,
and `h⁰ = χ` for ample bundles on abelian varieties; or, for `#Γ ∈ k^×`,
`q_* 𝒪_A = ⊕_χ P_χ` and `h⁰(M ⊗ P_χ) = h⁰(t_x^* M) = h⁰(M)`.)
With `#Γ_n = N²` (`natCard_Γ`), `GlueLevelPolarized` follows from the curve-specific

* **`LevelPullbackClass K`** (named): there is an invertible `M` on `B_n` with `q_n^* M` ample
  and `h⁰(J × J', q_n^* M) = N²`. Mathematically `M` is the descent of `L ⊠ L'` (Mumford §23
  Thm 2: a level subgroup over `Γ_n` exists — this is the only place `Γ̃_n` enters), and
  `h⁰(L ⊠ L') = h⁰(L) h⁰(L') = N · N` (Künneth in degree 0, `dim L(N·O) = N` proved as
  `finrank_rrSpace`).

`levelSectionDescent_of_h0Mul : GlueH0Mul → LevelPullbackClass K → LevelSectionDescent K`, and
`deligneBound_of_levelSect` runs the chain to Deligne.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelSect

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil RamanujanWeil.Arith.Deuring.Geom.G7.DGeom
  RamanujanWeil.Ihara Stacks.EtaleCohomology Stacks.PicardFunctor
  AlgebraicGeometry.ModuliEllipticCurves.Weierstrass TensorProduct
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent RamanujanWeil.Arith.Deuring.Geom.G7.AmpleDescent

open scoped Classical

/-! ### Finding 1: `LevelSectionDescent` is principal polarization of every `B_n` -/

section Polarized

variable (K : Type u) [Field K] [Fintype K]

/-- **Every level quotient `B_n` is principally polarized** (named; the content of
`LevelSectionDescent`). Same quantifiers as `LevelSectionDescent`. -/
def GlueLevelPolarized : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W') (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
    ∀ (h : DGeomGaps W S ℓ) (h' : DGeomGaps W' S' ℓ)
      (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))) (n : ℕ)
      (_ : CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n)
        (v n)) (G : Glue (Γ ℓ v n)),
      PrincipallyPolarized (AlgebraicClosure K) G.B

variable {K}

/-- `LevelSectionDescent ⟹ GlueLevelPolarized` (ampleness by Stacks 0B5V, `h⁰ = 1` from
`finrank_famInv_eq_one`). -/
theorem glueLevelPolarized_of_levelSectionDescent (hD : LevelSectionDescent K) :
    GlueLevelPolarized K := by
  intro W W' _ _ S S' ℓ hℓ hodd hk h h' v n L G
  obtain ⟨M, hM, hqM, hamp, ⟨e⟩⟩ := hD W W' S S' ℓ hℓ hodd hk h h' v n L G
  letI := overInst G.B
  letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
    (AlgebraicClosure K) G.B.left M
  refine ⟨M, hM, isAmple_of_isAmple_pullback_glue G M hamp, ?_⟩
  rw [e.finrank_eq]
  exact finrank_famInv_eq_one h h' v hℓ hk n L

/-- `GlueLevelPolarized ⟹ LevelSectionDescent`: the bridge `Γ(B_n, M) ≃ famInv` is a dimension
statement, both sides being one-dimensional. -/
theorem levelSectionDescent_of_glueLevelPolarized (hP : GlueLevelPolarized K) :
    LevelSectionDescent K := by
  intro W W' _ _ S S' ℓ hℓ hodd hk h h' v n L G
  obtain ⟨M, hM, hamp, hfin⟩ := hP W W' S S' ℓ hℓ hodd hk h h' v n L G
  letI := overInst G.B
  have hqM : Stacks.Ample.IsInvertibleModule (S.J ⊗ S'.J).left
      ((Scheme.Modules.pullback G.q.left).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback G.q.left M
  refine ⟨M, hM, hqM, (isAmple_iff_isAmple_pullback_glue G M).1 hamp, ?_⟩
  letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
    (AlgebraicClosure K) G.B.left M
  have h1 := finrank_famInv_eq_one h h' v hℓ hk n L
  have : FiniteDimensional (AlgebraicClosure K) Γ(M, ⊤) :=
    Module.finite_of_finrank_eq_succ hfin
  have : FiniteDimensional (AlgebraicClosure K) (famInv h h' v n L) :=
    Module.finite_of_finrank_eq_succ h1
  haveI : Module.Free (AlgebraicClosure K) Γ(M, ⊤) := Module.Free.of_divisionRing _ _
  letI : AddCommGroup (rrSpace (Wbar W) (ℓ ^ (n + 1)) ⊗[AlgebraicClosure K]
      rrSpace (Wbar W') (ℓ ^ (n + 1))) := TensorProduct.addCommGroup
  letI : AddCommGroup (famInv h h' v n L) := Submodule.addCommGroup _
  haveI : Module.Free (AlgebraicClosure K) (famInv h h' v n L) :=
    Module.Free.of_divisionRing _ _
  exact ⟨LinearEquiv.ofFinrankEq _ _ (hfin.trans h1.symm)⟩

/-- **`LevelSectionDescent` is exactly principal polarization of the level quotients.** -/
theorem levelSectionDescent_iff : LevelSectionDescent K ↔ GlueLevelPolarized K :=
  ⟨glueLevelPolarized_of_levelSectionDescent, levelSectionDescent_of_glueLevelPolarized⟩

end Polarized

/-! ### `#Γ_n = N²` -/

section Card

variable {k : Type u} [Field k] [IsAlgClosed k] {E E' : Over (Spec (.of k))} [GrpObj E]
  [GrpObj E'] [AlgebraicGeometry.IsAbelianVariety k E] [AlgebraicGeometry.IsAbelianVariety k E']

/-- The graph map is injective. -/
theorem grHom_injective (ℓ : ℕ) (u : ∀ n : ℕ, Tor E (ℓ ^ (n + 1)) ≃+ Tor E' (ℓ ^ (n + 1)))
    (n : ℕ) : Function.Injective (grHom ℓ u n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : pt x.toAdd = 1 := by
    have := congrArg (· ≫ fst E E') hx
    simpa [grHom, MonObj.one_comp] using this
  have : x.toAdd = 0 := pt_injective (by rw [h1, pt_zero])
  simpa using this

/-- `#Γ_n = #E[ℓⁿ⁺¹]`. -/
theorem natCard_Γ (ℓ : ℕ) (u : ∀ n : ℕ, Tor E (ℓ ^ (n + 1)) ≃+ Tor E' (ℓ ^ (n + 1))) (n : ℕ) :
    Nat.card (Γ ℓ u n) = Nat.card (Tor E (ℓ ^ (n + 1))) := by
  rw [Γ, ← Nat.card_congr (MonoidHom.ofInjective (grHom_injective ℓ u n)).toEquiv]
  rfl

end Card

/-! ### Finding 2: `h⁰(M) = 1` from `h⁰`-multiplicativity along the quotient -/

section H0

/-- **`h⁰` is multiplicative along a G6 quotient (named, general, curve-free).** For a quotient
`q : A → B = A/Γ` of an abelian variety over `k = k̄` by a finite `Γ ⊆ A(k)` and an ample
invertible `M` on `B`, `h⁰(A, q^* M) = #Γ · h⁰(B, M)`.

Mumford, *Abelian varieties*, §12 (`q` is a `Γ`-torsor), §16 (`χ(f^*M) = deg f · χ(M)`; vanishing
theorem: `h⁰ = χ` for ample `M`). For `#Γ ∈ k^×` also: `q_* 𝒪_A = ⊕_{χ ∈ Γ^∨} P_χ` with
`P_χ ∈ Pic⁰(B)`, and `M ⊗ P_χ ≅ t_x^* M` for ample `M`. -/
def GlueH0Mul : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
    [AlgebraicGeometry.IsAbelianVariety k A] (Γ : Subgroup (Pt A)) [Finite Γ] (G : Glue Γ)
    (M : G.B.left.Modules) [Stacks.Ample.IsInvertibleModule G.B.left M],
    Stacks.Ample.IsAmple G.B.left M →
      letI := overInst G.B
      letI := overInst A
      letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule k
        G.B.left M
      letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule k
        A.left ((Scheme.Modules.pullback G.q.left).obj M)
      Module.finrank k Γ((Scheme.Modules.pullback G.q.left).obj M, ⊤) =
        Nat.card Γ * Module.finrank k Γ(M, ⊤)

variable (K : Type u) [Field K] [Fintype K]

/-- **The pullback class of the level quotient (named, curve-specific).** There is an invertible
`M` on `B_n` with `q_n^* M` ample and `h⁰(J × J', q_n^* M) = N²` (`N = ℓⁿ⁺¹`).

Mathematically `M` descends `L ⊠ L'`, `L = 𝒪(N·O)`, along `q_n` (Mumford §23 Thm 2, the level
subgroup `Γ̃_n` lying over `Γ_n`), and `h⁰(L ⊠ L') = N · N` by Künneth in degree 0 and
`finrank_rrSpace`. -/
def LevelPullbackClass : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W') (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
    ∀ (h : DGeomGaps W S ℓ) (h' : DGeomGaps W' S' ℓ)
      (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))) (n : ℕ)
      (_ : CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n)
        (v n)) (G : Glue (Γ ℓ v n)),
      letI := overInst (S.J ⊗ S'.J)
      ∃ (M : G.B.left.Modules) (_ : Stacks.Ample.IsInvertibleModule G.B.left M),
        Stacks.Ample.IsAmple (S.J ⊗ S'.J).left ((Scheme.Modules.pullback G.q.left).obj M) ∧
        letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
          (AlgebraicClosure K) (S.J ⊗ S'.J).left ((Scheme.Modules.pullback G.q.left).obj M)
        Module.finrank (AlgebraicClosure K) Γ((Scheme.Modules.pullback G.q.left).obj M, ⊤) =
          (ℓ ^ (n + 1)) ^ 2

variable {K}

/-- **`GlueLevelPolarized` from `h⁰`-multiplicativity and the pullback class**:
`N² = h⁰(q^* M) = #Γ_n · h⁰(M) = N² · h⁰(M)`. -/
theorem glueLevelPolarized_of_h0Mul (hH : GlueH0Mul.{u}) (hC : LevelPullbackClass K) :
    GlueLevelPolarized K := by
  intro W W' _ _ S S' ℓ hℓ hodd hk h h' v n L G
  obtain ⟨M, hM, hamp, hdim⟩ := hC W W' S S' ℓ hℓ hodd hk h h' v n L G
  have := isAbelianVariety_tensor S.J S'.J
  have hfinΓ := finite_Γ (E := S.J) (E' := S'.J) ℓ v hℓ hk n
  have hqM : Stacks.Ample.IsInvertibleModule (S.J ⊗ S'.J).left
      ((Scheme.Modules.pullback G.q.left).obj M) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback G.q.left M
  have hampB := isAmple_of_isAmple_pullback_glue G M hamp
  have hmul := hH (AlgebraicClosure K) (S.J ⊗ S'.J) (Γ ℓ v n) G M hampB
  letI := overInst G.B
  letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
    (AlgebraicClosure K) G.B.left M
  refine ⟨M, hM, hampB, ?_⟩
  have hcard : Nat.card (Γ ℓ v n) = (ℓ ^ (n + 1)) ^ 2 := by
    rw [natCard_Γ, natCard_tor ℓ hℓ hk n, Jac.JacSite.dim_J]
  rw [hdim, hcard] at hmul
  have hpos : 0 < (ℓ ^ (n + 1)) ^ 2 := pow_pos (pow_pos hℓ.pos _) _
  have := hmul.symm
  rw [mul_eq_left₀ hpos.ne'] at this
  exact this

/-- **`LevelSectionDescent` from `h⁰`-multiplicativity and the pullback class.** -/
theorem levelSectionDescent_of_h0Mul (hH : GlueH0Mul.{u}) (hC : LevelPullbackClass K) :
    LevelSectionDescent K :=
  levelSectionDescent_of_glueLevelPolarized (glueLevelPolarized_of_h0Mul hH hC)

/-- `LevelPullbackClass` is also necessary given `GlueH0Mul`: from a principal polarization `M`,
`h⁰(q^* M) = N² · 1`. -/
theorem levelPullbackClass_of_glueLevelPolarized (hH : GlueH0Mul.{u})
    (hP : GlueLevelPolarized K) : LevelPullbackClass K := by
  intro W W' _ _ S S' ℓ hℓ hodd hk h h' v n L G
  obtain ⟨M, hM, hamp, hfin⟩ := hP W W' S S' ℓ hℓ hodd hk h h' v n L G
  have := isAbelianVariety_tensor S.J S'.J
  have hfinΓ := finite_Γ (E := S.J) (E' := S'.J) ℓ v hℓ hk n
  have hmul := hH (AlgebraicClosure K) (S.J ⊗ S'.J) (Γ ℓ v n) G M hamp
  refine ⟨M, hM, (isAmple_iff_isAmple_pullback_glue G M).1 hamp, ?_⟩
  rw [hmul]
  have hcard : Nat.card (Γ ℓ v n) = (ℓ ^ (n + 1)) ^ 2 := by
    rw [natCard_Γ, natCard_tor ℓ hℓ hk n, Jac.JacSite.dim_J]
  rw [hcard]
  letI := overInst G.B
  letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
    (AlgebraicClosure K) G.B.left M
  have hfin' : Module.finrank (AlgebraicClosure K) Γ(M, ⊤) = 1 := hfin
  rw [hfin', mul_one]

end H0

/-! ### The chain to Deligne -/

/-- The Deligne split with `LevelSectionDescent` replaced by the pullback class
(`GlueH0Mul` is one general hypothesis). -/
def LevelSectSplitAll : Prop :=
  GlueH0Mul.{0} ∧
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    DGeomGapsAll (GaloisField p n) ∧ LevelPullbackClass (GaloisField p n) ∧
      PrincipalFiniteness (GaloisField p n)

/-- **Deligne's bound from `GlueH0Mul`, the pullback class, D-geom inputs and Θ + J + C.** -/
theorem deligneBound_of_levelSect (h : LevelSectSplitAll) : RamanujanTau.DeligneBound :=
  deligneBound_of_levelDescent' fun p _ n hn =>
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    have h' := h.2 p n hn
    ⟨h'.1, levelSectionDescent_of_h0Mul h.1 h'.2.1, h'.2.2⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelSect
