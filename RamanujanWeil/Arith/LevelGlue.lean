import RamanujanWeil.Arith.LevelDescentSections
import RamanujanWeil.Arith.DeuringG7Tate

/-!
# Any `Glue` quotient is the translation quotient (LS4)

For a finite subgroup `Γ ⊆ A(k)` of a commutative group object `A`, a `Glue Γ` (a quotient with
the universal property among homomorphisms) and a translation quotient
`Q : TranslationQuotient (constJ Γ)` are isomorphic under `A` (`exists_iso_glue`). So Galois
descent along `Q.q` (`LevelGalois`) transports to `G.q`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

open RamanujanWeil.Arith.Deuring.Geom.G6 RamanujanWeil.Arith.Deuring.Geom.G7

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  {Γ : Subgroup (Pt A)}

attribute [local instance] constModObj

/-- `constJ` kills everything `G.q` kills. -/
lemma constJ_comp_eq_one (G : Glue Γ) : constJ Γ ≫ G.q = 1 := by
  refine hom_ext_of_constantGroupSchemePoint (𝟙 _) fun h => ?_
  have e := pullback_fst_comp_eq Γ (𝟙 _) h
  rw [Category.comp_id] at e
  have e2 := constantGroupSchemePoint_constJ Γ h
  rw [MonObj.comp_one, ← Category.assoc, e, Category.assoc, Category.assoc,
    reassoc_of% e2, (G.ker _).2 h.2, MonObj.comp_one]

/-- **The `Glue` quotient is the translation quotient.** -/
theorem exists_iso_glue (G : Glue Γ) (Q : TranslationQuotient (constJ Γ)) :
    ∃ e : Q.B ≅ G.B, Q.q ≫ e.hom = G.q := by
  obtain ⟨β, hβ, hβq⟩ := Q.exists_isMonHom_desc G.q (constJ_comp_eq_one G)
  obtain ⟨β', ⟨hβ', hβ'q⟩, -⟩ := G.univ Q.B Q.q fun h hh => by
    rw [(Q.comp_q_eq_one_iff' h)]
    exact ⟨_, constantGroupSchemePoint_constJ Γ ⟨h, hh⟩⟩
  have h1 : β ≫ β' = 𝟙 _ := Q.desc_unique _ _ (by rw [reassoc_of% hβq, hβ'q, Category.comp_id])
  have h2 : β' ≫ β = 𝟙 _ := G.cancel _ _ (by rw [reassoc_of% hβ'q, hβq, Category.comp_id])
  exact ⟨⟨β, β', h1, h2⟩, hβq⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois
