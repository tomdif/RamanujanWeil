import RamanujanWeil.Arith.TAlbR5_A7
import RamanujanWeil.Arith.TAlbR6_A10
import RamanujanWeil.Arith.TAlbR2_A13a
import RamanujanWeil.Arith.TFix1_Comm

/-!
# Leaf A11 (ThetaAlbanese): the Riemann identity `φ_B ∘ u = aj⁻¹`

`u = curveToB : X ⟶ B` (A4), `φ_B = phiB … (curveToB …) : B ⟶ J` (A7), `aj : X ⟶ J` the library
Abel–Jacobi map (classifying map of `[Δ] − [{σ} × X]` on `X ×_K̄ X`, family over the second
factor).

The proof consumes leaf A10 in the orientation of `TAlbR6_A10` (`D(a, b) = ι b · u(a)⁻¹`, `a` the
fibre coordinate, `b` the base coordinate) as the explicit hypothesis
`hD : DifferenceMapDivisor …`, i.e. `Q(D) = [Δ] + [{σ} × X] + pr_b^* N`.

Argument. On `X × X` put `Λ = B_Q(u(a), u(b))`, so `u ≫ φ_B = cl(Λ)` (A7, `comp_phiB`).
With `w = u⁻¹ · ι σ` we have `D = w(a) · u(b)`, hence, by the definition of `B_Q`, the
theorem of the cube (A8's shift formula) and `B_Q(−x, y) = −B_Q(x, y)`,
`Q(D) = Q(w(a)) − Λ + (base pullback)`. Together with A10,
`Λ + ([Δ] − [{σ}×X]) = H + (base pullback)`, `H = Q(w(a)) − 2[{σ}×X]`, a class that only depends
on the fibre coordinate. Hence `(u ≫ φ_B) · aj = cl(H)` (seesaw), and `cl(H)` is invariant under
restriction along the constant map `c : X ⟶ X`, `b ↦ σ`, so it is constant, equal to its value
at `σ`, which is `φ_B(u σ) · aj(σ) = 1`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR7

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlbR3

/-! ### Generic helpers -/

/-- Pure algebra for the final class identity. -/
theorem alg_identity {G : Type*} [AddCommGroup G] (QD Qw Λ pA pN dP cP : G)
    (e1 : QD = Qw - Λ + pA) (e2 : QD = dP + cP + pN) :
    pA - pN = (Λ + (dP - cP)) - (Qw - cP - cP) := by
  rw [e1] at e2
  rw [show pA = dP + cP + pN - Qw + Λ by rw [← e2]; abel]
  abel

/-- Pure algebra: `a + p + (-l + q) = a - l + (p + q)`. -/
theorem alg_rearrange {G : Type*} [AddCommGroup G] (a p l q : G) :
    a + p + (-l + q) = a - l + (p + q) := by
  abel

/-- `Q(x + y) = Q x + Q y + B_Q(x, y)`. -/
theorem map_add_eq_cubeBilin {M G : Type*} [AddCommGroup M] [AddCommGroup G] (Q : M → G)
    (x y : M) : Q (x + y) = Q x + Q y + Stacks.QuadraticMap.cubeBilin Q x y := by
  unfold Stacks.QuadraticMap.cubeBilin
  abel

section Generic

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)

/-- Degree zero transfers across a base pullback. -/
theorem hasDegreeZero_of_sub_eq {T : BigFppfOver S (Spec (.of k)) hk}
    {x y : picardAt S hX hk f T}
    (N : Stacks.Picard.ofScheme ((BigFppfOver.toScheme S (Spec (.of k)) hk).obj T))
    (h : Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f T) N = x - y)
    (hx : HasDegreeZero S hX hk f σ hσ T x) : HasDegreeZero S hX hk f σ hσ T y := by
  have hex := exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom S hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ) T
    (Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f T) N)
  have h0 := hex.2 ⟨N, rfl⟩
  have hy : y = x - Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f T) N := by
    rw [h, sub_sub_cancel]
  rw [HasDegreeZero, hy, map_sub, h0, sub_zero]
  exact hx

omit [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)] in
/-- `picardMap` is additive (subtraction). -/
theorem picardMap_sub {T T' : BigFppfOver S (Spec (.of k)) hk} (g : T' ⟶ T)
    (a b : picardAt S hX hk f T) :
    picardMap S hX hk f g (a - b) = picardMap S hX hk f g a - picardMap S hX hk f g b :=
  map_sub (Stacks.Picard.schemePullbackClassHom (baseChangeMap S hX hk f g)) a b

omit [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)] in
/-- The restriction of a class `Q(w ∘ pr_X)` that only depends on the fibre coordinate. -/
theorem picardMap_classQ_fst (B : Over (Spec (.of k))) [GrpObj B]
    (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    {T T' : BigFppfOver S (Spec (.of k)) hk} (g : T' ⟶ T) (w : curveOver S hX hk f ⟶ B) :
    picardMap S hX hk f g (classQ B L₀ hL (Additive.ofMul
        (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ w))) =
      classQ B L₀ hL (Additive.ofMul
        (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫ w)) := by
  rw [picardMap, Stacks.PicardFunctor.baseChangeMap_eq_lift]
  refine (schemePullbackClass_classQ B L₀ hL _ _).trans ?_
  exact congrArg (fun z => classQ B L₀ hL (Additive.ofMul z)) (lift_fst_assoc _ _ _)

end Generic

/-! ### The Riemann identity -/

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.TAlbR2
  RamanujanWeil.Arith.TAlbR4 RamanujanWeil.Arith.TAlbR5 RamanujanWeil.Arith.TAlbR6

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- The map `w = u⁻¹ · ι σ : X ⟶ B`. -/
abbrev wMap : curveOver S hX hk f ⟶ B :=
  (curveToB T S hX hk f hf)⁻¹ * (toUnit _ ≫ basePt T)

/-- Commutative-group identity behind `D = w(a) · u(b)`. -/
theorem comm_aux {G : Type*} [CommGroup G] (a b t : G) :
    b * (a * t⁻¹)⁻¹ = (a * t⁻¹)⁻¹ * t * (b * t⁻¹) := by
  rw [_root_.mul_assoc, _root_.mul_comm t, inv_mul_cancel_right, _root_.mul_comm]

/-- `D = w(a) · u(b)`. -/
theorem differenceMap_eq_mul :
    differenceMap T S hX hk f hf =
      fst _ _ ≫ wMap T S hX hk f hf * snd _ _ ≫ curveToB T S hX hk f hf := by
  have ht1 : fst (curveOver S hX hk f) (curveOver S hX hk f) ≫ toUnit _ ≫ basePt T =
      toUnit _ ≫ basePt T := by
    rw [← Category.assoc, toUnit_unique (fst _ _ ≫ toUnit _) (toUnit _)]
  have ht2 : snd (curveOver S hX hk f) (curveOver S hX hk f) ≫ toUnit _ ≫ basePt T =
      toUnit _ ≫ basePt T := by
    rw [← Category.assoc, toUnit_unique (snd _ _ ≫ toUnit _) (toUnit _)]
  rw [differenceMap_def, wMap, curveToB, pointedMap]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, ht1, ht2]
  exact comm_aux _ _ _

/-- `B_Q(-x, y) = -B_Q(x, y)` for `Q = classQ` on an abelian variety. -/
theorem cubeBilin_classQ_neg_left {P : Over (Spec (.of (AlgebraicClosure K)))}
    (x y : Additive (P ⟶ B)) :
    Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL) (-x) y =
      -Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL) x y :=
  (Stacks.QuadraticMap.cubeBilinLeft (classQ_cube' B L₀ hL) y).map_neg x

theorem schemePullbackClass_add' {X Y : Scheme.{u}} (h : X ⟶ Y) (a b : Stacks.Picard.ofScheme Y) :
    Stacks.Picard.schemePullbackClass h (a + b) =
      Stacks.Picard.schemePullbackClass h a + Stacks.Picard.schemePullbackClass h b :=
  map_add (Stacks.Picard.schemePullbackClassHom h) a b

/-- `Q(w(a))` on `X × X`. -/
abbrev qW : picardAt S hX hk f (curveObj S hX hk f) :=
  classQ B L₀ hL (Additive.ofMul
    (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫ wMap T S hX hk f hf))

/-- `Λ = B_Q(u(a), u(b))` on `X × X`. -/
abbrev lamUU : picardAt S hX hk f (curveObj S hX hk f) :=
  Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
    (Additive.ofMul (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫ curveToB T S hX hk f hf))
    (Additive.ofMul (snd (curveOver S hX hk f) (curveOver S hX hk f) ≫ curveToB T S hX hk f hf))

/-- The class `Q(u) + B_Q(ι σ, u)` on the base factor `X`. -/
abbrev mA : Stacks.Picard.ofScheme
    ((BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj (curveObj S hX hk f)) :=
  classQ B L₀ hL (Additive.ofMul (curveToB T S hX hk f hf)) +
    Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
      (Additive.ofMul (toUnit _ ≫ basePt T)) (Additive.ofMul (curveToB T S hX hk f hf))

/-- Pullback from the base factor. -/
abbrev pbBase (M : Stacks.Picard.ofScheme
    ((BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj (curveObj S hX hk f))) :
    picardAt S hX hk f (curveObj S hX hk f) :=
  Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f (curveObj S hX hk f)) M

/-- **The class of the difference map**: `Q(D) = Q(w(a)) − Λ + pr_b^*(Q(u) + B_Q(ι σ, u))`. -/
theorem classQ_differenceMap :
    classQD T S hX hk f hf L₀ hL =
      qW T S hX hk f hf L₀ hL - lamUU T S hX hk f hf L₀ hL + pbBase T S hX hk f (mA T S hX hk f hf L₀ hL) := by
  show classQ B L₀ hL (Additive.ofMul (differenceMap T S hX hk f hf)) =
    classQ B L₀ hL (Additive.ofMul
        (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫ wMap T S hX hk f hf)) -
      Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
        (Additive.ofMul (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫
          curveToB T S hX hk f hf))
        (Additive.ofMul (snd (curveOver S hX hk f) (curveOver S hX hk f) ≫
          curveToB T S hX hk f hf)) +
      Stacks.Picard.schemePullbackClass (snd (curveOver S hX hk f) (curveOver S hX hk f)).left
        (classQ B L₀ hL (Additive.ofMul (curveToB T S hX hk f hf)) +
          Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
            (Additive.ofMul (toUnit _ ≫ basePt T))
            (Additive.ofMul (curveToB T S hX hk f hf)))
  rw [differenceMap_eq_mul, ofMul_mul, map_add_eq_cubeBilin (classQ B L₀ hL)]
  have e3 := cubeBilin_const_eq B L₀ hL (classQ_cube' B L₀ hL)
    (curveToB T S hX hk f hf)⁻¹ (basePt T) (curveToB T S hX hk f hf)
  have e4 : Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
      (Additive.ofMul (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫
        (curveToB T S hX hk f hf)⁻¹))
      (Additive.ofMul (snd (curveOver S hX hk f) (curveOver S hX hk f) ≫
        curveToB T S hX hk f hf)) =
      -Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
          (Additive.ofMul (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫
            curveToB T S hX hk f hf))
          (Additive.ofMul (snd (curveOver S hX hk f) (curveOver S hX hk f) ≫
            curveToB T S hX hk f hf)) := by
    rw [GrpObj.comp_inv, ofMul_inv]
    exact cubeBilin_classQ_neg_left L₀ hL _ _
  have e5 := (schemePullbackClass_classQ B L₀ hL (snd (curveOver S hX hk f)
    (curveOver S hX hk f)) (Additive.ofMul (curveToB T S hX hk f hf))).symm
  rw [e3, e4, schemePullbackClass_add']
  rw [show classQ B L₀ hL (Additive.ofMul (snd (curveOver S hX hk f) (curveOver S hX hk f) ≫
      curveToB T S hX hk f hf)) = _ from e5]
  exact alg_rearrange _ _ _ _

/-- The constant map `c : X ⟶ X`, `b ↦ σ`, as a morphism of the site. -/
def constSelf : curveObj S hX hk f ⟶ curveObj S hX hk f :=
  (fullyFaithful_overPost_bigFppfInclusion S (Spec (.of (AlgebraicClosure K))) hk).preimage
    (toUnit (curveOver S hX hk f) ≫ basePoint T S hX hk f hf :
      (Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f) ⟶
        (Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f))

theorem post_map_constSelf :
    (Over.post (X := S.obj hk) S.inclusion).map (constSelf T S hX hk f hf) =
      toUnit (curveOver S hX hk f) ≫ basePoint T S hX hk f hf :=
  Functor.FullyFaithful.map_preimage _ _

set_option linter.unnecessarySimpa false in
theorem testMap_constSelf_comp_constantPoint :
    testMap S hk (constSelf T S hX hk f hf) ≫
        constantPoint S hX hk f T.σ (hσf T S hX hk f hf) =
      constantPoint S hX hk f T.σ (hσf T S hX hk f hf) := by
  apply Over.OverMorphism.ext
  show S.inclusion.map (constSelf T S hX hk f hf).left ≫ (S.inclusion.map f ≫ T.σ) =
    S.inclusion.map f ≫ T.σ
  have h1 : S.inclusion.map (constSelf T S hX hk f hf).left =
      (toUnit (curveOver S hX hk f) ≫ basePoint T S hX hk f hf).left :=
    congrArg Over.Hom.left (post_map_constSelf T S hX hk f hf)
  have h2 : (toUnit (curveOver S hX hk f)).left = S.inclusion.map f := by
    have := Over.w (toUnit (curveOver S hX hk f))
    simpa using this
  rw [h1, Over.comp_left, h2]
  show (S.inclusion.map f ≫ T.σ) ≫ S.inclusion.map f ≫ T.σ = S.inclusion.map f ≫ T.σ
  rw [Category.assoc, ← Category.assoc T.σ, hσf T S hX hk f hf, Category.id_comp]

/-- `[{σ} × X]` is invariant under restriction along the constant map. -/
theorem picardMap_constSelf_constP :
    picardMap S hX hk f (constSelf T S hX hk f hf) (constP T S hX hk f hf) =
      constP T S hX hk f hf := by
  show picardMap S hX hk f (constSelf T S hX hk f hf)
      (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)).picardClass =
    (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)).picardClass
  rw [TAlbR2A13a.constantFamily_eq S hX hk f T.σ (hσf T S hX hk f hf),
    TAlbR2A13a.picardMap_ptFam, testMap_constSelf_comp_constantPoint]

/-- The fibre-only class `H = Q(w(a)) − 2 [{σ} × X]`. -/
abbrev fibreClass : picardAt S hX hk f (curveObj S hX hk f) :=
  qW T S hX hk f hf L₀ hL - constP T S hX hk f hf - constP T S hX hk f hf

/-- `H` is invariant under restriction along the constant map. -/
theorem picardMap_constSelf_fibreClass :
    picardMap S hX hk f (constSelf T S hX hk f hf) (fibreClass T S hX hk f hf L₀ hL) =
      fibreClass T S hX hk f hf L₀ hL := by
  show picardMap S hX hk f (constSelf T S hX hk f hf)
      (qW T S hX hk f hf L₀ hL - constP T S hX hk f hf - constP T S hX hk f hf) =
    qW T S hX hk f hf L₀ hL - constP T S hX hk f hf - constP T S hX hk f hf
  rw [picardMap_sub, picardMap_sub, picardMap_constSelf_constP]
  congr 2
  exact picardMap_classQ_fst S hX hk f B L₀ hL _ _

/-- **Leaf A11 (Riemann identity)**: `u ≫ φ_B = aj⁻¹`, given leaf A10 (`hD`, the
difference-map divisor `Q(D) = [Δ] + [{σ} × X] + pr_b^* N`, `D(a, b) = ι b · u(a)⁻¹`). -/
theorem curveToB_comp_phiB (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    curveToB T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) =
      (abelJacobi S hX hk f T.σ (hσf T S hX hk f hf))⁻¹ := by
  obtain ⟨N₀, hN₀⟩ := hD
  have hΛ : HasDegreeZero S hX hk f T.σ (hσf T S hX hk f hf) (curveObj S hX hk f)
      (lamUU T S hX hk f hf L₀ hL) :=
    hasDegreeZero_lam S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL
      (curveToB T S hX hk f hf) (curveObj S hX hk f) (curveToB T S hX hk f hf)
  have hA := hasDegreeZero_familyClass_sub S hX hk f T.σ (hσf T S hX hk f hf)
    (curveObj S hX hk f) (diagonalFamily S hX hk f)
    (constantFamily S hX hk f T.σ (hσf T S hX hk f hf))
  have hΛA := hasDegreeZero_add S hX hk f T.σ (hσf T S hX hk f hf) hΛ hA
  -- the class identity `(Λ + A) − H = pr_b^* N`
  have key := alg_identity _ _ _ _ _ _ _ (classQ_differenceMap T S hX hk f hf L₀ hL) hN₀
  have hN : pbBase T S hX hk f (mA T S hX hk f hf L₀ hL - N₀) =
      (lamUU T S hX hk f hf L₀ hL + abelJacobiClass S hX hk f T.σ (hσf T S hX hk f hf)) -
        fibreClass T S hX hk f hf L₀ hL :=
    (schemePullbackClass_sub _ _ _).trans key
  have hH := hasDegreeZero_of_sub_eq S hX hk f T.σ (hσf T S hX hk f hf) _ hN hΛA
  have hcl := (classifyingMap_eq_classifyingMap_iff S hX hk f T.σ (hσf T S hX hk f hf) _
    hΛA hH).2 ⟨_, hN⟩
  have hadd := classifyingMap_add S hX hk f T.σ (hσf T S hX hk f hf) _ hΛ hA
  have hu := comp_phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)
    (curveObj S hX hk f) (curveToB T S hX hk f hf)
  -- `Φ = (u ≫ φ_B) · aj`
  have hΦ : classifyingMap S hX hk f T.σ (hσf T S hX hk f hf) _ _ hH =
      (curveToB T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)) *
        abelJacobi S hX hk f T.σ (hσf T S hX hk f hf) :=
    hcl.symm.trans (hadd.trans (congrArg (· * classifyingMap S hX hk f T.σ
      (hσf T S hX hk f hf) _ _ hA) hu.symm))
  -- `Φ` is invariant under the constant map
  have hfix := (classifyingMap_comp S hX hk f T.σ (hσf T S hX hk f hf)
    (constSelf T S hX hk f hf) _ hH).trans
    (classifyingMap_congr S hX hk f T.σ (hσf T S hX hk f hf)
      (picardMap_constSelf_fibreClass T S hX hk f hf L₀ hL) _ hH)
  rw [post_map_constSelf, hΦ] at hfix
  have hajσ : basePoint T S hX hk f hf ≫ abelJacobi S hX hk f T.σ (hσf T S hX hk f hf) = 1 :=
    curvePowerZeroBasePoint_comp_abelJacobi S hX hk f T.σ (hσf T S hX hk f hf)
  have hP : (curveToB T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)) *
        abelJacobi S hX hk f T.σ (hσf T S hX hk f hf) = 1 := by
    calc (curveToB T S hX hk f hf ≫
          phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)) *
          abelJacobi S hX hk f T.σ (hσf T S hX hk f hf)
        = (toUnit (curveOver S hX hk f) ≫ basePoint T S hX hk f hf) ≫
            ((curveToB T S hX hk f hf ≫
              phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)) *
              abelJacobi S hX hk f T.σ (hσf T S hX hk f hf)) := hfix.symm
      _ = toUnit (curveOver S hX hk f) ≫ (basePoint T S hX hk f hf ≫
            ((curveToB T S hX hk f hf ≫
              phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)) *
              abelJacobi S hX hk f T.σ (hσf T S hX hk f hf))) := Category.assoc _ _ _
      _ = 1 := by
        rw [MonObj.comp_mul, ← Category.assoc (basePoint T S hX hk f hf),
          basePoint_comp_curveToB, one_comp_phiB, hajσ, _root_.mul_one, MonObj.comp_one]
  exact eq_inv_of_mul_eq_one_left hP

end Theta

end RamanujanWeil.Arith.TAlbR7
