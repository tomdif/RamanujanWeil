import RamanujanWeil.Arith.TDichR9_H6
import RamanujanWeil.Arith.TIface2_Chain

/-!
# Leaf H7 (dichotomy) — package an integral `Θ = Z(t)` as a `ThetaCurveGeom`

Let `B = (J × J')/Γ_n` be a level quotient with its level polarization `P`, and `0 ≠ t ∈ Γ(B, P.L)`
with integral zero scheme `Θ = Z(t)`. Then `Θ`, embedded by `Θ ↪ B` followed by the translation by
`b = 1`, is a `ThetaCurveGeom G.B`, which gives the left disjunct of `ThetaDichotomyLvl`.

* `IsThetaCurve`: `L = P.L` (invertible, ample, `h⁰ = 1`), the section `t`, `b = 1`, `j = Iso.refl`.
* `IsCurve`: integral + proper (closed immersion followed by the proper `B → Spec K̄`), and
  `dim Θ = 1` (TDich3_A5, `Θ` nonempty since integral, `dim B = 2`).
* `Smooth`: leaves H5 + H6 (smooth, or normalization of genus `≤ 1`, the latter excluded).
* `genus = 2`: leaf H1.
* geometrically irreducible: irreducible over the separably closed `K̄`.
* projective: a proper curve over a field is H-projective.
* a point `σ`: a closed point of a nonempty quasi-compact scheme of finite type over `K̄`.

The structure morphism `incl ≫ B.hom` agrees with `Θ ↪ B → Spec K̄` because translations live over
the base (`Over.w`). The `IsThetaCurveΨ` clause of the spec is not needed for the level form.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR10H7

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

section Generic

variable {K : Type u} [Field K]

/-- A rational point of an integral scheme proper over an algebraically closed field. -/
theorem exists_section {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of k)) [IsProper g] [IsIntegral X] : ∃ σ : Spec (.of k) ⟶ X, σ ≫ g = 𝟙 _ := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  have : Nonempty X := IsIntegral.nonempty
  exact Stacks.PicardFunctor.exists_section_of_isAlgClosed k g

/-- The geometric properties of an integral proper one-dimensional scheme over `k = k̄`. -/
theorem curve_props {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of k)) [IsProper g] [IsIntegral X] (hd : topologicalKrullDim X = 1) :
    IsCurve k g ∧ GeometricallyIrreducible g ∧ IsProjectiveVariety k g ∧
      IsProjectiveMorphism g := by
  have : IsCurve k g := (isCurve_iff k g).2 ⟨TDichR9.isVariety_of_isProper g, hd⟩
  have hp : IsProjectiveMorphism g := isProjectiveMorphism_of_isProper_of_isCurve k g
  exact ⟨this, geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _,
    (isProjectiveVariety_iff k g).2 ⟨inferInstance, hp⟩, hp⟩

/-- **Packaging (generic).** An embedding `incl : X ⟶ B.left` which is a theta curve, with `X`
integral of dimension one, `incl ≫ B.hom` proper and smooth of genus `2`, is a `ThetaCurveGeom`.
The point `σ` is a rational point of `X`. -/
def mkThetaCurveGeom (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B] {X : Scheme.{u}}
    (incl : X ⟶ B.left) (hT : IsThetaCurve B incl) [IsIntegral X]
    [hp : IsProper (incl ≫ B.hom)] (hd : topologicalKrullDim X = 1) (hsm : Smooth (incl ≫ B.hom))
    (hg : genus (incl ≫ B.hom) = 2) : ThetaCurveGeom B where
  X := X
  incl := incl
  isTheta := hT
  isCurve := (curve_props (incl ≫ B.hom) hd).1
  geomIrred := (curve_props (incl ≫ B.hom) hd).2.1
  smooth := hsm
  proper := hp
  projVar := (curve_props (incl ≫ B.hom) hd).2.2.1
  projMor := (curve_props (incl ≫ B.hom) hd).2.2.2
  genus_eq := hg
  σ := (exists_section (incl ≫ B.hom)).choose
  hσ := (exists_section (incl ≫ B.hom)).choose_spec

/-- Same, with the hypotheses stated on a morphism `g` equal to `incl ≫ B.hom`. -/
def mkThetaCurveGeom' (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B]
    {X : Scheme.{u}} (incl : X ⟶ B.left) (hT : IsThetaCurve B incl) [IsIntegral X]
    (g : X ⟶ Spec (.of (AlgebraicClosure K))) (hgi : incl ≫ B.hom = g) [hp : IsProper g]
    (hd : topologicalKrullDim X = 1) (hsm : Smooth g) (hg : genus g = 2) : ThetaCurveGeom B :=
  haveI : IsProper (incl ≫ B.hom) := hgi ▸ hp
  mkThetaCurveGeom B incl hT hd (hgi ▸ hsm) (hgi ▸ hg)

end Generic

/-! ### The level quotient -/

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR6G4
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G4 RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7H1

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- **Leaf H7 (dichotomy): `theta_left`, level form.** For the level quotient
`B = (J × J')/Γ_n` (`ℓ` prime, invertible in `K̄`) with its level polarization `P`, and
`0 ≠ t ∈ Γ(B, P.L)` whose zero scheme `Θ = Z(t)` is integral, the left disjunct of
`ThetaDichotomyLvl` holds (with this `t` and `b = 1`). -/
theorem theta_left_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) (t : Γ(P.L, ⊤)) (ht : t ≠ 0)
    (hint : IsIntegral (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme) :
    ∃ (t : Γ(P.L, ⊤)) (_ : t ≠ 0) (b : Pt G.B) (T : ThetaCurveGeom G.B)
      (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme),
      T.incl = j.hom ≫
        (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
          (transl b).left := by
  letI := isInvertible_L P
  have : IsIntegral G.B.left := isIntegral_B G
  have hsm : Smooth ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
      G.B.hom) := by
    rcases TDichR8H5.theta_smooth_or_low_level hℓ hk P t ht hint with hs | hl
    · exact hs
    · exact absurd hl (TDichR9H6.not_low_genus_level hℓ hk P t ht hint)
  have hg := genus_theta_level hℓ hk P t ht hint
  have hd : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme
      = 1 := by
    haveI : Nonempty (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme :=
      IsIntegral.nonempty
    have := TDich3.topologicalKrullDim_theta_eq (AlgebraicClosure K) G.B.hom P.L
      (topologicalKrullDim_B' hℓ G) t ht
    rw [this]; rfl
  have hT : IsThetaCurve G.B
      ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
        (transl (1 : Pt G.B)).left) :=
    ⟨P.L, P.inv, P.amp, P.h0, t, ht, 1, Iso.refl _, (Category.id_comp _).symm⟩
  have hw : ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
      (transl (1 : Pt G.B)).left) ≫ G.B.hom =
      (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom := by
    rw [Category.assoc, Over.w]
  refine ⟨t, ht, 1, mkThetaCurveGeom' G.B _ hT _ hw hd hsm hg,
    Iso.refl (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme, ?_⟩
  exact (Category.id_comp _).symm

/-- **Leaf H7 combined with leaf G4.** If `Θ = Z(t)` has a unique one-dimensional component, of
multiplicity one, the left disjunct of `ThetaDichotomyLvl` holds. -/
theorem theta_left_level_of_mult {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1) →
      ∃ (t : Γ(P.L, ⊤)) (_ : t ≠ 0) (b : Pt G.B) (T : ThetaCurveGeom G.B)
        (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme),
        T.incl = j.hom ≫
          (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
            (transl b).left := by
  intro t ht h
  exact theta_left_level hℓ hk P t ht (theta_integral_level hℓ P t ht h).1

end Level

variable (K : Type u) [Field K] [Fintype K]

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface
  Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil RamanujanWeil.Ihara

/-- **`ThetaDichotomyLvl` in the integral case.** If on every level quotient some nonzero section
of the level polarization has an integral zero scheme, `ThetaDichotomyLvl K` holds (through the
left disjunct). This checks that `theta_left_level` produces exactly the left disjunct. -/
theorem thetaDichotomyLvl_of_integral
    (h : ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
      (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
      ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
        ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
          (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
          (G : Glue (Γ ℓ v n)) (P : LevelPolarization S S' v hv n G),
          ∃ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
            IsIntegral (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme) :
    ThetaDichotomyLvl K := by
  intro W W' _ _ S S' htr hp hlt ℓ hℓ hodd hk v hv n G P
  obtain ⟨t, ht, hint⟩ := h W W' S S' htr hp hlt ℓ hℓ hodd hk v hv n G P
  exact Or.inl (theta_left_level hℓ hk P t ht hint)


end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR10H7
