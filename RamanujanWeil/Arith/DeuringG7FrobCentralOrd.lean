import RamanujanWeil.Arith.DeuringPLink

/-!
# A3-ord, G7 Θ + J: ordinary Frobenius commutes with every homomorphism (dimension one)

`docs/ARITH_DEURING_G7_FROBCENTRAL.md` §2. Setting: `k` algebraically closed of characteristic
`p`, `X`, `Z` one-dimensional abelian variety with `Good π_X t p^s`, `Good π_Z t p^s` (same `t`,
`p ∤ t`, `s ≠ 0`), and `π_X`, `π_Z` **injective on `k`-points** (the purely inseparable root; for
a Frobenius Jacobian this is `π ≫ Ψ = F_X`).

* **`exists_pTorsion`** (`p`-rank one): `X(k)[p] ≠ 0`. Otherwise `V = t − π` is injective on
  points too, so `(V^s)^* k(X) ⊆ k(X)^{q} ⊆ π^* k(X)` and `V^s = π ≫ h`. Expanding
  `(t − π)^s = t^s + Q(π)·π` gives `[t^s] = π ≫ (h − Q(π))`, so `q ∣ deg [t^s] = t^{2s}`, `p ∣ t`.
* `torsion_addEquiv`: `X(k)[p^b] ≅ ℤ/p^b` (Stacks: `≅ (ℤ/p^b)^f` with `f ≤ 1`, and `f ≠ 0`).
* `exists_scalar`: on `X(k)[p^{b+1}]`, `π` is multiplication by an integer `a` with
  `a² − ta + q ≡ 0 (mod p^{b+1})` and `p ∤ a`.
* **`comm_of_good`**: every homomorphism `f : X ⟶ Z` satisfies `f ≫ π_Z = π_X ≫ f`. The two
  scalars `a`, `a'` are unit roots of the same quadratic, and
  `(a − a')(a + a' − t) ≡ 0` with `a + a' − t ≡ t ≢ 0 (mod p)`, so `a ≡ a'`; the commutator kills
  every `X(k)[p^{b+1}]`, an infinite set, so it is trivial (`eq_one_of_infinite_pointKer`).

This is the input "`End(E)` is commutative for ordinary `E`" in the form needed by
`FrobeniusCentral`; no `p`-adic Tate modules, Deuring lifting or quaternion algebras are used.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open scoped CategoryTheory.MonObj

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

namespace RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Dual2
  RamanujanWeil.Arith.Deuring.Radicial RamanujanWeil.Arith.Deuring.G8
  RamanujanWeil.Arith.Deuring.G8Int RamanujanWeil.Arith.Deuring.PLink
  RamanujanWeil.Arith.Deuring.Geom.G7

variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Over (Spec (.of k))} [GrpObj X]
  [GrpObj Z] [AlgebraicGeometry.IsAbelianVariety k X] [AlgebraicGeometry.IsAbelianVariety k Z]

/-- The quadratic relation on points: `π(π z) − t·π z + q·z = 0`. -/
theorem quad_points (π : X ⟶ X) [IsMonHom π] (t q : ℤ)
    (hpoly : endPolyEval π (Polynomial.X ^ 2 - C t * Polynomial.X + C q) = 1) (z : Pt X) :
    (z ≫ π ≫ π) / (z ≫ π) ^ t * z ^ q = 1 := by
  have h := congrArg (z ≫ ·) hpoly
  simp only [MonObj.comp_one] at h
  rw [endPolyEval_quadratic_eq, MonObj.comp_mul, GrpObj.comp_div, GrpObj.comp_zpow,
    comp_zpow_id] at h
  rw [← Category.assoc]
  exact h

/-! ### `p`-rank one -/

set_option maxHeartbeats 1600000 in
/-- **`p`-rank one.** If `p ∤ t` and `π` is injective on points, `X(k)` has a point of order
`p`. -/
theorem exists_pTorsion (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hX : abelianVarietyDimension X = 1) (π : X ⟶ X) [IsMonHom π] (t : ℤ) (s : ℕ) (hs : s ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ t) (hG : Good π t (p ^ s))
    (hinj : ∀ x : Pt X, x ≫ π = 1 → x = 1) :
    ∃ x : Pt X, x ≠ 1 ∧ x ^ p = 1 := by
  classical
  by_contra hno
  push Not at hno
  -- `V` is injective on points
  have hVinj : ∀ y : Pt X, y ≫ vOf π t = 1 → y = 1 := by
    intro y hy
    by_contra hy1
    have hyπ : y ≫ π = y ^ t := by
      have h := hy
      unfold vOf at h
      rw [MonObj.comp_mul, GrpObj.comp_zpow, comp_zpow_id, zpow_neg_one] at h
      exact inv_mul_eq_one.mp h
    have hyq : y ^ ((p ^ s : ℕ) : ℤ) = 1 := by
      have h := quad_points π t _ hG.poly y
      rwa [← Category.assoc, hyπ, GrpObj.zpow_comp, hyπ, div_self', one_mul] at h
    obtain ⟨m, hym, hymp⟩ := exists_pow_order_p p s y hy1 (by exact_mod_cast hyq)
    exact hno _ hym hymp
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have hq1 : homDegree (vOf π t) ≠ 1 := by
    rw [hG.degV]
    exact (Nat.one_lt_pow hs hp.out.one_lt).ne'
  haveI := isDominant_of_ne_one hX hX π (ne_one_of_injective hX π hinj)
  haveI := isDominant_of_ne_one hX hX (cpow (vOf π t) (s' + 1))
    (ne_one_of_injective hX _ (cpow_injective (vOf π t) hVinj (s' + 1)))
  obtain ⟨e, hdeg, hpow⟩ := exists_pow_mem_of_injective p hX hX π hinj
  have he : e = s' + 1 := by
    rw [hG.deg] at hdeg
    exact (Nat.pow_right_injective hp.out.two_le hdeg).symm
  subst he
  have hmem : ∀ y : X.left.functionField,
      functionFieldMap (cpow (vOf π t) (s' + 1)).left y ∈ (functionFieldMap π.left).range := by
    intro y
    obtain ⟨w, hw⟩ := functionFieldMap_cpow_eq_pow p hX (vOf π t) hVinj hq1 s' y
    rw [hw]
    exact hpow w
  obtain ⟨h, hh, hπh⟩ := exists_comp_eq_of_mem hX hX hX π hinj (cpow (vOf π t) (s' + 1)) hmem
  haveI := hh
  -- the algebra in `End(X)`
  set m := s' + 1 with hm
  set R := postcompSubring X
  set P : R := postcompOf π with hP
  set H : R := postcompOf h with hH
  have h1 : ((t : R) - P) ^ m = H * P := by
    rw [hP, ← postcompOf_vOf, ← postcompOf_cpow, hH, ← postcompOf_comp,
      postcompOf_congr hπh]
  obtain ⟨Q, hQ⟩ : (Polynomial.X : ℤ[X]) ∣ (C t - Polynomial.X) ^ m - C (t ^ m) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    simp
  have hQ' : (C t - Polynomial.X) ^ m - C (t ^ m) = Q * Polynomial.X := by
    rw [hQ, mul_comm]
  have h2 : ((t : R) - P) ^ m - ((t ^ m : ℤ) : R) = aeval P Q * P := by
    have := congrArg (aeval P) hQ'
    simpa [map_sub, map_pow, aeval_X, aeval_C, map_mul] using this
  have h3 : ((t ^ m : ℤ) : R) = (H - aeval P Q) * P := by
    rw [sub_mul, ← h2, ← h1]
    abel
  have hEmem : H - aeval P Q ∈ homSub X := by
    refine sub_mem (postcompOf_mem_homSub h) ?_
    show IsMonHom (postcompHom (aeval (postcompOf π) Q))
    exact isMonHom_endPolyEval π Q
  haveI hgE : IsMonHom (postcompHom (H - aeval P Q)) := hEmem
  set g := postcompHom (H - aeval P Q) with hg
  haveI : IsMonHom ((𝟙 X) ^ (t ^ m)) := isMonHom_zpow_of_isCommMonObj _ _
  have h4 : π ≫ g = (𝟙 X) ^ (t ^ m) := by
    apply eq_of_postcompOf_eq
    rw [postcompOf_comp, postcompOf_zpow_id]
    simp only [hg, postcompOf_postcompHom, h3]
    rw [hP]
  have h5 := congrArg homDegree h4
  rw [homDegree_comp hX hX hX, hG.deg, homDegree_eq_endDegree ((𝟙 X) ^ (t ^ m))] at h5
  have h6 := endDegree_zpow_id_eq_pow X (t ^ m)
  rw [hX, mul_one] at h6
  have h7 : ((p ^ m : ℕ) : ℤ) ∣ (t ^ m) ^ 2 := by
    rw [← h6, ← h5]
    push_cast
    exact dvd_mul_right _ _
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h8 : (p : ℤ) ∣ (t ^ m) ^ 2 :=
    (dvd_pow_self (p : ℤ) hs).trans (by exact_mod_cast h7)
  exact hpt (hpi.dvd_of_dvd_pow (hpi.dvd_of_dvd_pow h8))


/-! ### The `p`-power torsion is cyclic of order `p^b` -/

/-- **`X(k)[p^b] ≅ ℤ/p^b`** in the ordinary case. -/
theorem torsion_addEquiv (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hX : abelianVarietyDimension X = 1) (π : X ⟶ X) [IsMonHom π] (t : ℤ) (s : ℕ) (hs : s ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ t) (hG : Good π t (p ^ s))
    (hinj : ∀ x : Pt X, x ≫ π = 1 → x = 1) (b : ℕ) :
    Nonempty (AddSubgroup.torsionBy (Additive (Pt X)) ((p ^ b : ℕ) : ℤ) ≃+ ZMod (p ^ b)) := by
  obtain ⟨f, hf, hiso⟩ := exists_torsionBy_char_pow_addEquiv k X p hp.out.pos
  rw [hX] at hf
  have hf1 : f = 1 := by
    rcases Nat.lt_or_ge f 1 with h0 | h1
    · exfalso
      have hf0 : f = 0 := by omega
      subst hf0
      obtain ⟨x, hx1, hxp⟩ := exists_pTorsion p hX π t s hs hpt hG hinj
      obtain ⟨e⟩ := hiso 1
      let z : AddSubgroup.torsionBy (Additive (Pt X)) ((p ^ 1 : ℕ) : ℤ) :=
        ⟨Additive.ofMul x, (Submodule.mem_torsionBy_iff _ _).mpr (by
          rw [← ofMul_zpow, pow_one, zpow_natCast, hxp, ofMul_one])⟩
      have hz : z = 0 := e.injective (Subsingleton.elim _ _)
      apply hx1
      have := congrArg (fun w => Additive.toMul w.1) hz
      exact this
    · omega
  subst hf1
  obtain ⟨e⟩ := hiso b
  exact ⟨e.trans (AddEquiv.piUnique fun _ : Fin 1 => ZMod (p ^ b))⟩

/-- **`π` acts on `X(k)[p^{b+1}]` as a unit root of `X² − tX + q`.** -/
theorem exists_scalar (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hX : abelianVarietyDimension X = 1) (π : X ⟶ X) [IsMonHom π] (t : ℤ) (s : ℕ) (hs : s ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ t) (hG : Good π t (p ^ s))
    (hinj : ∀ x : Pt X, x ≫ π = 1 → x = 1) (b : ℕ) :
    ∃ a : ℤ, (∀ y : Pt X, y ^ ((p ^ (b + 1) : ℕ) : ℤ) = 1 → y ≫ π = y ^ a) ∧
      ((p ^ (b + 1) : ℕ) : ℤ) ∣ a * a - t * a + ((p ^ s : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ a := by
  classical
  obtain ⟨e⟩ := torsion_addEquiv p hX π t s hs hpt hG hinj (b + 1)
  set N : ℕ := p ^ (b + 1) with hN
  haveI : NeZero N := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set g₀ := e.symm 1 with hg₀
  set g : Pt X := Additive.toMul g₀.1 with hg
  have hmem : ∀ y : Pt X, y ^ (N : ℤ) = 1 →
      Additive.ofMul y ∈ AddSubgroup.torsionBy (Additive (Pt X)) (N : ℤ) := fun y hy =>
    (Submodule.mem_torsionBy_iff _ _).mpr (by rw [← ofMul_zpow, hy, ofMul_one])
  have hgN : g ^ (N : ℤ) = 1 := by
    have h := (Submodule.mem_torsionBy_iff _ _).mp g₀.2
    rw [hg, ← toMul_zsmul]
    exact congrArg Additive.toMul h
  have hsmul : ∀ m : ℤ, e (m • g₀) = (m : ZMod N) := fun m => by
    rw [map_zsmul, hg₀, AddEquiv.apply_symm_apply, zsmul_one]
  have hgen : ∀ y : Pt X, y ^ (N : ℤ) = 1 → ∃ m : ℤ, y = g ^ m := by
    intro y hy
    let ty : AddSubgroup.torsionBy (Additive (Pt X)) (N : ℤ) := ⟨Additive.ofMul y, hmem y hy⟩
    refine ⟨((e ty).val : ℤ), ?_⟩
    have h1 : ty = (((e ty).val : ℤ)) • g₀ := e.injective (by
      rw [hsmul, Int.cast_natCast, ZMod.natCast_zmod_val])
    have h2 := congrArg (fun w : AddSubgroup.torsionBy (Additive (Pt X)) (N : ℤ) =>
      Additive.toMul w.1) h1
    simp only [ty, toMul_ofMul] at h2
    rw [h2, hg, ← toMul_zsmul] <;> rfl
  have hfaith : ∀ m : ℤ, g ^ m = 1 → (N : ℤ) ∣ m := by
    intro m hm
    have h1 : m • g₀ = 0 := by
      apply Subtype.ext
      apply Additive.toMul.injective
      show Additive.toMul (m • g₀.1) = Additive.toMul 0
      rw [toMul_zsmul, ← hg, hm, toMul_zero]
    have h2 := hsmul m
    rw [h1, map_zero] at h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m N).mp h2.symm
  obtain ⟨a, ha⟩ := hgen (g ≫ π) (by rw [← GrpObj.zpow_comp, hgN, MonObj.one_comp])
  have hact : ∀ y : Pt X, y ^ (N : ℤ) = 1 → y ≫ π = y ^ a := by
    intro y hy
    obtain ⟨m, rfl⟩ := hgen y hy
    rw [GrpObj.zpow_comp, ha, ← zpow_mul, ← zpow_mul, mul_comm]
  refine ⟨a, hact, ?_, ?_⟩
  · apply hfaith
    have h := quad_points π t _ hG.poly g
    rw [← Category.assoc, ha, GrpObj.zpow_comp, ha] at h
    rw [zpow_add, zpow_sub, zpow_mul g a a, mul_comm t a, zpow_mul g a t, ← div_eq_mul_inv]
    exact h
  · rintro ⟨c, rfl⟩
    set y : Pt X := g ^ ((p ^ b : ℕ) : ℤ) with hy
    have hNb : (N : ℤ) = ((p ^ b : ℕ) : ℤ) * p := by rw [hN]; push_cast; ring
    have hyN : y ^ (N : ℤ) = 1 := by
      rw [hy, ← zpow_mul, mul_comm, zpow_mul, hgN, one_zpow]
    have hy1 : y ≠ 1 := by
      intro h1
      have h2 := hfaith _ h1
      rw [hN] at h2
      have h3 : p ^ (b + 1) ∣ p ^ b := by exact_mod_cast h2
      have h4 := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp h3
      omega
    apply hy1
    apply hinj
    rw [hact y hyN, hy, ← zpow_mul, show ((p ^ b : ℕ) : ℤ) * (p * c) = (N : ℤ) * c by
      rw [hNb]; ring, zpow_mul, hgN, one_zpow]

/-- `#X(k)[p^b] = p^b`. -/
theorem natCard_torsion (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hX : abelianVarietyDimension X = 1) (π : X ⟶ X) [IsMonHom π] (t : ℤ) (s : ℕ) (hs : s ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ t) (hG : Good π t (p ^ s))
    (hinj : ∀ x : Pt X, x ≫ π = 1 → x = 1) (b : ℕ) :
    Nat.card {z : Pt X | z ^ ((p ^ b : ℕ) : ℤ) = 1} = p ^ b := by
  obtain ⟨e⟩ := torsion_addEquiv p hX π t s hs hpt hG hinj b
  haveI : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let ε : {z : Pt X | z ^ ((p ^ b : ℕ) : ℤ) = 1} ≃
      AddSubgroup.torsionBy (Additive (Pt X)) ((p ^ b : ℕ) : ℤ) :=
    { toFun := fun z => ⟨Additive.ofMul z.1, (Submodule.mem_torsionBy_iff _ _).mpr (by
        have hz : (z.1 : Pt X) ^ ((p ^ b : ℕ) : ℤ) = 1 := z.2
        rw [← ofMul_zpow, hz, ofMul_one])⟩
      invFun := fun a => ⟨Additive.toMul a.1, by
        have h := (Submodule.mem_torsionBy_iff _ _).mp a.2
        show Additive.toMul a.1 ^ ((p ^ b : ℕ) : ℤ) = 1
        rw [← toMul_zsmul, h, toMul_zero]⟩
      left_inv := fun z => rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr (ε.trans e.toEquiv), Nat.card_zmod]

/-! ### Every homomorphism commutes with Frobenius -/

set_option maxHeartbeats 1600000 in
/-- **Ordinary Frobenius commutes with every homomorphism** of one-dimensional abelian varieties
with the same `t`, `q`, provided both Frobenii are injective on points. -/
theorem comm_of_good (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hX : abelianVarietyDimension X = 1) (hZ : abelianVarietyDimension Z = 1) (t : ℤ) (s : ℕ)
    (hs : s ≠ 0) (hpt : ¬ (p : ℤ) ∣ t) (πX : X ⟶ X) (πZ : Z ⟶ Z) [IsMonHom πX] [IsMonHom πZ]
    (hGX : Good πX t (p ^ s)) (hGZ : Good πZ t (p ^ s))
    (hinjX : ∀ x : Pt X, x ≫ πX = 1 → x = 1) (hinjZ : ∀ z : Pt Z, z ≫ πZ = 1 → z = 1)
    (f : X ⟶ Z) [IsMonHom f] : f ≫ πZ = πX ≫ f := by
  classical
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hpq : (p : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ hs
  set c : X ⟶ Z := (f ≫ πZ) * (πX ≫ f)⁻¹ with hc
  haveI : IsMonHom c := by rw [hc]; infer_instance
  -- `c` kills `X(k)[p^{b+1}]`
  have hkill : ∀ (b : ℕ) (y : Pt X), y ^ ((p ^ (b + 1) : ℕ) : ℤ) = 1 → y ≫ c = 1 := by
    intro b y hy
    obtain ⟨a, ha, hqa, hpa⟩ := exists_scalar p hX πX t s hs hpt hGX hinjX b
    obtain ⟨a', ha', hqa', hpa'⟩ := exists_scalar p hZ πZ t s hs hpt hGZ hinjZ b
    -- `a ≡ t ≡ a' (mod p)`
    have hat : ∀ x : ℤ, ¬ (p : ℤ) ∣ x → ((p ^ (b + 1) : ℕ) : ℤ) ∣ x * x - t * x +
        ((p ^ s : ℕ) : ℤ) → (p : ℤ) ∣ x - t := by
      intro x hx hq
      have h1 : (p : ℤ) ∣ x * x - t * x + ((p ^ s : ℕ) : ℤ) :=
        (by push_cast; exact dvd_pow_self _ (Nat.succ_ne_zero b) :
          (p : ℤ) ∣ ((p ^ (b + 1) : ℕ) : ℤ)).trans hq
      have h2 : (p : ℤ) ∣ x * (x - t) := by
        have := dvd_sub h1 hpq
        rw [show x * x - t * x + ((p ^ s : ℕ) : ℤ) - ((p ^ s : ℕ) : ℤ) = x * (x - t) by ring]
          at this
        exact this
      exact (hpi.dvd_or_dvd h2).resolve_left hx
    have hsum : ¬ (p : ℤ) ∣ a + a' - t := by
      intro h
      apply hpt
      have := dvd_sub h (dvd_add (hat a hpa hqa) (hat a' hpa' hqa'))
      rw [show a + a' - t - ((a - t) + (a' - t)) = t by ring] at this
      exact this
    have hcop : IsCoprime (a + a' - t) ((p ^ (b + 1) : ℕ) : ℤ) := by
      have hc1 : IsCoprime (p : ℤ) (a + a' - t) := (Prime.coprime_iff_not_dvd hpi).mpr hsum
      push_cast
      exact (hc1.pow_left (m := b + 1)).symm
    have hdiff : ((p ^ (b + 1) : ℕ) : ℤ) ∣ a' - a := by
      have h := dvd_sub hqa' hqa
      rw [show a' * a' - t * a' + ((p ^ s : ℕ) : ℤ) - (a * a - t * a + ((p ^ s : ℕ) : ℤ)) =
        (a + a' - t) * (a' - a) by ring] at h
      exact hcop.symm.dvd_of_dvd_mul_left h
    obtain ⟨k₀, hk₀⟩ := hdiff
    have hfy : (y ≫ f) ^ ((p ^ (b + 1) : ℕ) : ℤ) = 1 := by
      rw [← GrpObj.zpow_comp, hy, MonObj.one_comp]
    have e1 : (y ≫ f) ≫ πZ = (y ≫ f) ^ a := by
      rw [ha' _ hfy, show a' = a + ((p ^ (b + 1) : ℕ) : ℤ) * k₀ by rw [← hk₀]; ring, zpow_add,
        zpow_mul, hfy, one_zpow, mul_one]
    rw [hc, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, e1, ← Category.assoc,
      ha y hy, GrpObj.zpow_comp, mul_inv_cancel]
  -- the kernel of `c` is infinite
  have hinf : (pointKer c).Infinite := by
    intro hfin
    set M := (pointKer c).ncard
    have hsub : {z : Pt X | z ^ ((p ^ (M + 1) : ℕ) : ℤ) = 1} ⊆ pointKer c :=
      fun y hy => hkill M y hy
    have h1 := Set.ncard_le_ncard hsub hfin
    rw [← Nat.card_coe_set_eq, natCard_torsion p hX πX t s hs hpt hGX hinjX] at h1
    have h2 : M + 1 < p ^ (M + 1) := Nat.lt_pow_self hp.out.one_lt
    omega
  exact mul_inv_eq_one.mp (eq_one_of_infinite_pointKer hX c hinf)

end RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral
