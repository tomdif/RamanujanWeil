import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Structural coherence for inverse images of modules (bridge B6, coherence 2)

Conjugates (mates) of the structural isomorphisms of `Scheme.Modules.pullback`, against the
pullback–pushforward adjunctions, are the structural isomorphisms of `pushforward`, which are
strict. This makes any two parallel structural isomorphisms between iterated inverse images
equal.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The conjugate of `pullbackCongr` is `pushforwardCongr`. -/
lemma conjugateEquiv_pullbackCongr_hom {f g : X ⟶ Y} (h : f = g) :
    conjugateEquiv (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
      (pullbackCongr h).hom = (pushforwardCongr h).inv := by
  subst h
  ext M U : 3
  simp [pullbackCongr, conjugateEquiv_apply_app]

/-- The conjugate of `(pullbackComp f g).hom` is `(pushforwardComp f g).inv`. -/
lemma conjugateEquiv_pullbackComp_hom {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (pullbackPushforwardAdjunction (f ≫ g))
      ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
      (pullbackComp f g).hom = (pushforwardComp f g).inv := by
  have h := conjugateEquiv_comm (adj₁ := pullbackPushforwardAdjunction (f ≫ g))
    (adj₂ := (pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackComp f g).inv_hom_id
  rw [conjugateEquiv_pullbackComp_inv] at h
  exact (Iso.comp_hom_eq_id _).1 h

lemma pullbackCongr_hom_app_eq {W W' : Scheme.{u}} {u v : W ⟶ W'} (h : u = v) (M : W'.Modules) :
    (pullbackCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h; simp [pullbackCongr]

/-- `pullbackComp` against a congruence in the second argument. -/
lemma pullbackComp_inv_congr_right {W₁ W₂ W₃ : Scheme.{u}} (m : W₁ ⟶ W₂) {u v : W₂ ⟶ W₃}
    (h : u = v) (M : W₃.Modules) :
    (pullbackComp m u).inv.app M ≫ (pullback m).map ((pullbackCongr h).hom.app M) =
      (pullbackCongr (by rw [h] : m ≫ u = m ≫ v)).hom.app M ≫ (pullbackComp m v).inv.app M := by
  subst h; simp [pullbackCongr]

/-- `pullbackComp` against a congruence in the first argument. -/
lemma pullbackComp_inv_congr_left {W₁ W₂ W₃ : Scheme.{u}} {u v : W₁ ⟶ W₂} (h : u = v)
    (a : W₂ ⟶ W₃) (M : W₃.Modules) :
    (pullbackComp u a).inv.app M ≫ (pullbackCongr h).hom.app ((pullback a).obj M) =
      (pullbackCongr (by rw [h] : u ≫ a = v ≫ a)).hom.app M ≫ (pullbackComp v a).inv.app M := by
  subst h; simp [pullbackCongr]

section Coherence

variable {A X : Scheme.{u}} (f : A ⟶ X) (m₁ m₂ : A ⟶ A) (a₁ a₂ : X ⟶ X)
  (h₁ : m₁ ≫ f = f ≫ a₁) (h₂ : m₂ ≫ f = f ≫ a₂)

include h₁ h₂ in
lemma h₁₂_eq : (m₁ ≫ m₂) ≫ f = f ≫ (a₁ ≫ a₂) := by
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

/-- The left structural chain `(m₁ ≫ m₂)^* f^* ⟶ f^* a₁^* a₂^*`, componentwise. -/
def chainL (F : X.Modules) :
    (pullback (m₁ ≫ m₂)).obj ((pullback f).obj F) ⟶
      (pullback f).obj ((pullback a₁).obj ((pullback a₂).obj F)) :=
  (pullbackComp m₁ m₂).inv.app ((pullback f).obj F) ≫
    (pullback m₁).map ((pullbackComp m₂ f).hom.app F ≫ (pullbackCongr h₂).hom.app F ≫
      (pullbackComp f a₂).inv.app F) ≫
    (pullbackComp m₁ f).hom.app ((pullback a₂).obj F) ≫
    (pullbackCongr h₁).hom.app ((pullback a₂).obj F) ≫
    (pullbackComp f a₁).inv.app ((pullback a₂).obj F)

/-- The right structural chain, through the composite. -/
def chainR (F : X.Modules) :
    (pullback (m₁ ≫ m₂)).obj ((pullback f).obj F) ⟶
      (pullback f).obj ((pullback a₁).obj ((pullback a₂).obj F)) :=
  (pullbackComp (m₁ ≫ m₂) f).hom.app F ≫
    (pullbackCongr (h₁₂_eq f m₁ m₂ a₁ a₂ h₁ h₂)).hom.app F ≫
    (pullbackComp f (a₁ ≫ a₂)).inv.app F ≫ (pullback f).map ((pullbackComp a₁ a₂).inv.app F)

/-- Associativity, componentwise. -/
lemma assoc_app {W₁ W₂ W₃ W₄ : Scheme.{u}} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (h : W₃ ⟶ W₄)
    (M : W₄.Modules) :
    (pullbackComp f (g ≫ h)).inv.app M ≫ (pullback f).map ((pullbackComp g h).inv.app M) ≫
      (pullbackComp f g).hom.app ((pullback h).obj M) ≫ (pullbackComp (f ≫ g) h).hom.app M =
    eqToHom (by simp) := by
  have := congrArg (fun α => α.app M) (pseudofunctor_associativity f g h)
  simpa using this

lemma formB {W₁ W₂ W₃ W₄ : Scheme.{u}} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (h : W₃ ⟶ W₄)
    (M : W₄.Modules) :
    (pullbackComp f (g ≫ h)).inv.app M ≫ (pullback f).map ((pullbackComp g h).inv.app M) ≫
      (pullbackComp f g).hom.app ((pullback h).obj M) =
    eqToHom (by simp) ≫ (pullbackComp (f ≫ g) h).inv.app M := by
  refine (Iso.eq_comp_inv ((pullbackComp (f ≫ g) h).app M)).2 ?_
  simpa only [Iso.app_hom, Category.assoc] using assoc_app f g h M

lemma formA {W₁ W₂ W₃ W₄ : Scheme.{u}} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (h : W₃ ⟶ W₄)
    (M : W₄.Modules) :
    (pullbackComp f g).inv.app ((pullback h).obj M) ≫ (pullback f).map ((pullbackComp g h).hom.app M) =
    (pullbackComp (f ≫ g) h).hom.app M ≫ eqToHom (by simp) ≫ (pullbackComp f (g ≫ h)).inv.app M := by
  have hB := formB f g h M
  have hB' : (pullback f).map ((pullbackComp g h).inv.app M) ≫
      (pullbackComp f g).hom.app ((pullback h).obj M) =
      (pullbackComp f (g ≫ h)).hom.app M ≫ eqToHom (by simp) ≫
        (pullbackComp (f ≫ g) h).inv.app M := by
    rw [← hB, Iso.hom_inv_id_app_assoc]
  have L1 : ((pullback f).map ((pullbackComp g h).inv.app M) ≫
      (pullbackComp f g).hom.app ((pullback h).obj M)) ≫
      ((pullbackComp f g).inv.app ((pullback h).obj M) ≫
        (pullback f).map ((pullbackComp g h).hom.app M)) = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  have R1 : ((pullback f).map ((pullbackComp g h).inv.app M) ≫
      (pullbackComp f g).hom.app ((pullback h).obj M)) ≫
      ((pullbackComp (f ≫ g) h).hom.app M ≫ eqToHom (by simp) ≫
        (pullbackComp f (g ≫ h)).inv.app M) = 𝟙 _ := by
    rw [hB']
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl
  exact (cancel_epi _).1 (L1.trans R1.symm)

lemma formC {W₁ W₂ W₃ W₄ : Scheme.{u}} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (h : W₃ ⟶ W₄)
    (M : W₄.Modules) :
    (pullbackComp (f ≫ g) h).inv.app M ≫ (pullbackComp f g).inv.app ((pullback h).obj M) =
    eqToHom (by simp) ≫ (pullbackComp f (g ≫ h)).inv.app M ≫
      (pullback f).map ((pullbackComp g h).inv.app M) := by
  have hB := formB f g h M
  have h1 : (pullbackComp f (g ≫ h)).inv.app M ≫ (pullback f).map ((pullbackComp g h).inv.app M) =
      eqToHom (by simp) ≫ (pullbackComp (f ≫ g) h).inv.app M ≫
        (pullbackComp f g).inv.app ((pullback h).obj M) := by
    rw [← cancel_mono ((pullbackComp f g).hom.app ((pullback h).obj M))]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hB
  rw [h1]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **Structural coherence.** -/
lemma chainL_eq_chainR (F : X.Modules) :
    chainL f m₁ m₂ a₁ a₂ h₁ h₂ F = chainR f m₁ m₂ a₁ a₂ h₁ h₂ F := by
  unfold chainL chainR
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (formA m₁ m₂ f F), reassoc_of% (pullbackComp_inv_congr_right m₁ h₂ F),
    reassoc_of% (formB m₁ f a₂ F), reassoc_of% (pullbackComp_inv_congr_left h₁ a₂ F),
    formC f a₁ a₂ F]
  simp only [pullbackCongr_hom_app_eq, eqToHom_trans_assoc]

/-- The factor isomorphism `m^* f^* F ⟶ f^* F` built from `ψ : a^* F ⟶ F` and `m ≫ f = f ≫ a`. -/
def xFac (m : A ⟶ A) (a : X ⟶ X) (h : m ≫ f = f ≫ a) (F : X.Modules)
    (ψ : (pullback a).obj F ⟶ F) : (pullback m).obj ((pullback f).obj F) ⟶ (pullback f).obj F :=
  (pullbackComp m f).hom.app F ≫ (pullbackCongr h).hom.app F ≫ (pullbackComp f a).inv.app F ≫
    (pullback f).map ψ

/-- **Composition law of the factor maps.** -/
theorem xFac_comp (F : X.Modules) (ψ₁ : (pullback a₁).obj F ⟶ F)
    (ψ₂ : (pullback a₂).obj F ⟶ F) :
    (pullbackComp m₁ m₂).inv.app ((pullback f).obj F) ≫
        (pullback m₁).map (xFac f m₂ a₂ h₂ F ψ₂) ≫ xFac f m₁ a₁ h₁ F ψ₁ =
      xFac f (m₁ ≫ m₂) (a₁ ≫ a₂) (h₁₂_eq f m₁ m₂ a₁ a₂ h₁ h₂) F
        ((pullbackComp a₁ a₂).inv.app F ≫ (pullback a₁).map ψ₂ ≫ ψ₁) := by
  have n1 := (pullbackComp m₁ f).hom.naturality ψ₂
  have n2 := (pullbackCongr h₁).hom.naturality ψ₂
  have n3 := (pullbackComp f a₁).inv.naturality ψ₂
  simp only [Functor.comp_map] at n1 n2 n3
  have key := chainL_eq_chainR f m₁ m₂ a₁ a₂ h₁ h₂ F
  unfold chainL chainR at key
  simp only [Functor.map_comp, Category.assoc] at key
  unfold xFac
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3, reassoc_of% key]

end Coherence

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.chainL_eq_chainR
