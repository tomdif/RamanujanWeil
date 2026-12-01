# A3-ord, G7: `LevelSectionDescent` reduced to principal polarization and `h⁰`-multiplicativity (2026-11-17)

This continues [level descent](ARITH_DEURING_G7_LEVELDESCENT.md) §3 and
[ample descent](ARITH_DEURING_G7_AMPLE.md). New files only:

| File | Imports | Content |
|---|---|---|
| `Arith/DeuringG7LevelSect.lean` | AmpleDescent | `levelSectionDescent_iff`; `natCard_Γ`; the named Props `GlueLevelPolarized`, `GlueH0Mul`, `LevelPullbackClass`; `levelSectionDescent_of_h0Mul`; `deligneBound_of_levelSect` |
| `Arith/DeuringG7LevelSectAxioms.lean` | | audit |

```lean
theorem levelSectionDescent_iff : LevelSectionDescent K ↔ GlueLevelPolarized K
theorem natCard_Γ (ℓ) (u) (n) : Nat.card (Γ ℓ u n) = Nat.card (Tor E (ℓ ^ (n + 1)))
theorem glueLevelPolarized_of_h0Mul (hH : GlueH0Mul) (hC : LevelPullbackClass K) :
    GlueLevelPolarized K
theorem levelSectionDescent_of_h0Mul (hH : GlueH0Mul) (hC : LevelPullbackClass K) :
    LevelSectionDescent K
theorem levelPullbackClass_of_glueLevelPolarized (hH : GlueH0Mul) (hP : GlueLevelPolarized K) :
    LevelPullbackClass K
theorem deligneBound_of_levelSect (h : LevelSectSplitAll) : RamanujanTau.DeligneBound
```

## 1. Finding: the bridge in `LevelSectionDescent` is only a dimension count

`LevelSectionDescent` asks for an invertible `M` on `B_n` with three properties:

* `q^*M` invertible and ample;
* `Γ(B_n, M) ≃ₗ famInv`, where `famInv = (L(N·O) ⊗ L(N·O)')^{Γ̃_n}`.

Each of these follows from `M` alone:

* `famInv` is one-dimensional (`finrank_famInv_eq_one`, already proved). So any `M` with
  `h⁰(M) = 1` gives `Γ(B_n, M) ≃ₗ famInv` (`LinearEquiv.ofFinrankEq`). No compatibility between
  `M` and the theta groups is required.
* `q^*M` is invertible for any invertible `M`
  (`Stacks.InvertiblePullback.isInvertibleModule_pullback`).
* `q^*M` is ample whenever `M` is (Stacks 0B5V forward, `isAmple_iff_isAmple_pullback_glue`).

Hence **`levelSectionDescent_iff`**: `LevelSectionDescent K ↔ GlueLevelPolarized K`. The right-hand
side says that every level quotient `B_n = (J × J')/Γ_n` is `PrincipallyPolarized`, under the
same quantifiers (`ℓ` an odd prime invertible in `k̄`, `DGeomGaps`, any `v`, a level structure at
`n`, any `Glue`).

The following items of the old 2.5–4k breakdown are therefore **not obligations of this Prop**:

* item (e), the equivariant Künneth identification `H⁰(J × J', L ⊠ L') ≅ L(N·O) ⊗ L(N·O)'`
  compatible with the theta-group actions;
* the section-level half of item (b), the module form of `RRStabilizerBridge`.

Any principal polarization of `B_n` suffices.

## 2. Reduction: `h⁰(M) = 1` from one general lemma

**`GlueH0Mul`** (named, general, curve-free). Let `q : A → B = A/Γ` be a G6 quotient, with `A` an
abelian variety over `k = k̄`. For every ample invertible `M` on `B`,

`h⁰(A, q^*M) = #Γ · h⁰(B, M)`.

Two proofs:

* Mumford §12, §16: `q` is a `Γ`-torsor, `χ(q^*M) = deg q · χ(M)`, and `h⁰ = χ` for ample
  bundles (vanishing theorem). This works in any characteristic.
* When `#Γ ∈ k^×`: `q_*𝒪_A = ⊕_{χ ∈ Γ^∨} P_χ` with `P_χ ∈ Pic⁰`, and `M ⊗ P_χ ≅ t_x^*M`.

**`natCard_Γ`** (proved): `#Γ_n = #E[ℓⁿ⁺¹]`. The graph map is injective (`grHom_injective`), and
with `natCard_tor` and `dim_J = 1` this gives `#Γ_n = N²`.

**`LevelPullbackClass K`** (named, curve-specific). There is an invertible `M` on `B_n` with:

* `q_n^*M` ample;
* `h⁰(J × J', q_n^*M) = N²`.

Mathematically `M` is the descent of `L ⊠ L'` (Mumford §23 Thm 2). This is now the **only** place
the level subgroup `Γ̃_n` enters, and only through its existence. Then
`h⁰(L ⊠ L') = h⁰(L) · h⁰(L') = N · N`, by Künneth in degree 0 and `finrank_rrSpace`.

**The proofs:**

* `glueLevelPolarized_of_h0Mul`:
  * `M` is ample by Stacks 0B5V descent (`isAmple_of_isAmple_pullback_glue`);
  * `N² = h⁰(q^*M) = N² · h⁰(M)`, so `h⁰(M) = 1`.
* `levelPullbackClass_of_glueLevelPolarized` gives the converse under `GlueH0Mul`. So, given the
  general lemma, `LevelPullbackClass` is *equivalent* to `LevelSectionDescent`: the reduction loses
  nothing.

**`LevelSectSplitAll`** is the hypothesis bundle for the Deligne chain:

`GlueH0Mul.{0} ∧ ∀ 𝔽_q, DGeomGapsAll ∧ LevelPullbackClass ∧ PrincipalFiniteness`.

`deligneBound_of_levelSect` derives Deligne from it, through `deligneBound_of_levelDescent'`.

## 3. Other routes considered

* **The function-field / divisor route** (`M = 𝒪_B(Θ)`, with `Θ` the image of the divisor of the
  `Γ̃`-invariant section). It needs Weil divisors and their line bundles on the surface `B_n`, or
  function fields of `B_n` and `J × J'` with a Künneth for `L(D)` on surfaces. Neither is in
  Stacks, Mathlib or this repo, so this route is not cheaper. Finding 1 also shows that its
  advantage (reusing the function-field `h⁰ = 1`) is unnecessary: the `h⁰` value is all that is
  used.
* **Equivariant module descent** (Stacks 023T plus a `Γ`-linearization). This is now needed only
  to produce *some* `M` with `q^*M ≅ L ⊠ L'` (`LevelPullbackClass`). The identification of
  invariant sections (old items (d) and (e)) is replaced by `GlueH0Mul`.

## 4. What remains

| Named Prop | Content | Available inputs | Estimate |
|---|---|---|---|
| **`GlueH0Mul`** (general) | `h⁰(q^*M) = #Γ · h⁰(M)` for ample `M` along a G6 quotient | Mumford RR/vanishing are not in Stacks. The cheapest route is `q_*𝒪_A = ⊕ P_χ` plus `M ⊗ P ≅ t_x^*M` (theorem of the square). | 0.8–1.5k |
| **`LevelPullbackClass K`** (curve) | (i) `L = 𝒪(N·O)` on `J`, invertible and ample, `h⁰ = N`; (ii) `L ⊠ L'` ample; (iii) `L ⊠ L'` descends along `q_n` (Mumford §23 Thm 2: linearization from `Γ̃_n`, then Stacks 023T); (iv) `h⁰(L ⊠ L') = N²` | (ii) is **Stacks 0DNK** (`Stacks.AmpleExternalTensor.isAmple_externalTensor`, for `pr₁^*L ⊗ pr₂^*N` on `pullback f g`). (iv): **degree-0 Künneth exists** in derived form (`AlgebraicGeometry.degreeZeroKunnethLinearEquiv`, `StacksFrontier/AlgebraicGeometry/Varieties/KunnethDegreeZeroGlobal.lean`); it needs a bridge from `H⁰RΓ` and `Lp^* ⊗^𝐋` to underived sections of the external tensor of invertible modules. Ampleness transport along isomorphisms: `Stacks.RelativeVeryAmple.isAmple_congr`. | (i) 0.3–0.5k, (iii) 1–1.5k, (iv) 0.3–0.6k |

The natural next split of `LevelPullbackClass` is into four parts:

* a module `𝒪(N·O)` on `J` (the PicBridge work);
* 0DNK, proved in Stacks;
* the descent statement `∃ M, q^*M ≅ L ⊠ L'`;
* the Künneth bridge.

It was not done here. Stating `L ⊠ L'` on `(S.J ⊗ S'.J).left` needs the identification of the
`Over`-tensor with `pullback S.J.hom S'.J.hom`, and `k`-linear transport of global sections along
it. That is technical overhead with no mathematical content, and it is best done together with the
`𝒪(N·O)` construction.

## 5. Audit

**Status (2026-11-17): build check pending.** Two `lake env lean` passes elaborated the file
against the then-current oleans:

* Pass 1 had two errors: `positivity` on `0 < (ℓ^(n+1))^2`, and `Module.Free` on `famInv`.
* Pass 2 left only the `famInv` instance errors, `AddCommGroup ↥famInv` and `Module.Free`.
* The current file supplies `TensorProduct.addCommGroup`, `Submodule.addCommGroup` and
  `Module.Free.of_divisionRing` explicitly.

Before that version could be checked, about 2450 upstream modules (Stacks and Mathlib) went stale
and started rebuilding in the shared tree. Under the one-build-at-a-time rule the final
`nice -n 10 lake build RamanujanWeil.Arith.DeuringG7LevelSectAxioms` was not run. Run it once
the dependency tree is rebuilt. The expected result is `[propext, Classical.choice, Quot.sound]`
throughout: no new axioms are introduced, and the Stacks inputs (`isInvertibleModule_pullback`,
0B5V) are already audited clean.

There is no `sorry`, `admit`, `native_decide` or `axiom`. No existing file was edited, and
`RamanujanWeil.lean` and the README are unchanged.
