# Theta/Jacobian model: `FrobeniusCentral` and `AbsFrobEpi`

This note discharges the two smallest inputs of
`RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ.thetaJacobianModel_of_gaps`
([theta/Jacobian reduction](ARITH_DEURING_G7_THETAJ.md)). The new entry point is

```lean
theorem RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral.thetaJacobianModel_of_gaps3
    (hΘ : ThetaDichotomy K) (hS : ThetaFrobStable K) (hJ : ThetaAlbanese K) :
    ThetaJacobianModel K
```

So `ThetaJacobianModel K` now depends only on `ThetaDichotomy`, `ThetaFrobStable` and
`ThetaAlbanese`. No existing file was edited. The proofs use no `sorry`, `admit`,
`native_decide` or new axioms.

| File | Content |
|---|---|
| `Arith/DeuringG7FrobCentralEpi.lean` | `epi_absoluteFrobenius`, `epi_absoluteFrobeniusPow`, **`absFrobEpi`** |
| `Arith/DeuringG7FrobCentralOrd.lean` | `exists_pTorsion` (`p`-rank one), `torsion_addEquiv`, `exists_scalar`, `natCard_torsion`, **`comm_of_good`** |
| `Arith/DeuringG7FrobCentral.lean` | `injective_of_isTwist`, **`frobeniusCentral`**, **`thetaJacobianModel_of_gaps3`** |
| `Arith/DeuringG7FrobCentralAxioms.lean` | audit (11 declarations) |

## 1. `AbsFrobEpi` (`DeuringG7FrobCentralEpi`)

The statement is true as written, and it holds in more generality than the hint suggests:
no separatedness of the target is needed.

The absolute Frobenius `F_X` is the identity on the underlying space. On every ring of sections
it acts as `f ↦ f^p`. Suppose `g, h : X ⟶ Y`, where `Y` is any scheme, satisfy
`F_X ≫ g = F_X ≫ h`. Then `g.base = h.base`. For each open `U ⊆ Y`, the two section maps agree
after composing with `f ↦ f^p` on `Γ(X, g⁻¹U)`. That map is injective when `X` is reduced and
`p = 0` on `X` (`pow_injective_of_isReduced`, which uses Mathlib's `frobenius_inj`). Therefore
`Scheme.Hom.ext` gives `g = h`. For powers of `F_X`, the result follows by `epi_comp`.

An abelian variety is geometrically integral, hence integral and reduced. This proves
`AbsFrobEpi K`.

## 2. `FrobeniusCentral`: it is not naturality

`π_n` is the linearised Frobenius: `π_n ≫ ψ_n = F_{B_n}`, where `ψ_n` is semilinear over
`F = Fq K` (`IsTwist`). Every `K̄`-morphism `α` commutes with the absolute Frobenius
`F_{B_n}` (`FX_nat`). However,

```
α ≫ π_n = π_n ≫ α   ⟺   α ≫ ψ_n = ψ_n ≫ α      (given F_{B_n} epi)
```

That is, centrality is exactly the statement that `α` is defined over `𝔽_q`
(`FrobDefined`, as in `frobDefined_of_central`). This is not a consequence of naturality. It is
false for supersingular curves, where `End_{K̄}(E)` is a quaternion order. The hypothesis
`p ∤ t` of `FrobeniusCentral` is therefore used essentially. The Prop as stated is true and is
not stronger than its use downstream: given `AbsFrobEpi`, it is equivalent to `FrobDefined`.

### 2a. Dimension one (`DeuringG7FrobCentralOrd`)

Setting: `k` is algebraically closed of characteristic `p`, and `X` is one-dimensional with
`Good π t p^s` (`π² − tπ + q = 0`, `deg π = deg(t − π) = q`), `p ∤ t`, `s ≠ 0`, and `π`
injective on `k`-points.

* **`p`-rank one (`exists_pTorsion`).** Suppose `X(k)[p] = 0`. Then `V = t − π` is also
  injective on points. Its powers satisfy `(V^s)^* k(X) ⊆ k(X)^{q}`
  (`functionFieldMap_cpow_eq_pow`), and `k(X)^q ⊆ π^* k(X)`
  (`exists_pow_mem_of_injective`, with `deg π = q`). By `exists_comp_eq_of_mem`, `V^s = π ≫ h`.
  In `End(X)`, `(t − π)^s = t^s + Q(π)·π`. Hence `[t^s] = π ≫ (h − Q(π))`, so
  `q ∣ deg[t^s] = t^{2s}` and `p ∣ t`.
* `torsion_addEquiv`: Stacks gives `X(k)[p^b] ≅ (ℤ/p^b)^f` with `f ≤ 1`, and `f ≠ 0` by the
  previous point. So `X(k)[p^b] ≅ ℤ/p^b`.
* `exists_scalar`: on the cyclic group `X(k)[p^{b+1}]`, `π` acts as multiplication by an integer
  `a`. This `a` satisfies `a² − ta + q ≡ 0 (mod p^{b+1})`, since the group has a faithful
  generator, and `p ∤ a`, since `π` is injective.
* **`comm_of_good`.** Let `X` and `Z` both satisfy the setting with the same `t, q`, and let
  `f : X ⟶ Z` be a homomorphism. For each `b`, take the scalars `a` and `a'` above. Then
  `a ≡ t ≡ a' (mod p)`, so `a + a' − t ≡ t` is a unit mod `p`. From
  `(a − a')(a + a' − t) ≡ 0 (mod p^{b+1})` we get `a ≡ a'`. Hence the commutator
  `f π_Z − π_X f` kills every `X(k)[p^{b+1}]`, of order `p^{b+1}`. So its kernel is infinite and
  the commutator is `0` (`eq_one_of_infinite_pointKer`).

No `p`-adic Tate modules, Deuring lifting or quaternion-algebra classification is used.

### 2b. The quotient `B_n` (`DeuringG7FrobCentral`)

1. `π_W` is injective on `K̄`-points (`injective_of_isTwist`). The reason is
   `π ≫ Ψ = F_X` with `Ψ(0) = 0` up to `F`, and `F` bijective on points. Also
   `Good π_W t q` (`PLink.good_frobeniusJacobian`). Both `W` and `W'` have the same `t`.
2. Let `α ∈ End(B_n)` and `c = α π_n − π_n α`. Each block `i^{(')} ≫ c ≫ p^{(')}` (`Glue.i`,
   `Glue.i'`, `Glue.p`, `Glue.p'`) is the commutator of a homomorphism between `J_W` and
   `J_{W'}` with Frobenius. By §2a it is `0`.
3. So `i ≫ c` takes values in `ker p ∩ ker p' = i(J_W) ∩ i'(J_{W'}) = i(J_W[ℓ^{n+1}])`
   (`Glue.exists_eq_of_comp_p`, `Glue.exists_eq_of_comp_p'`, `Glue.mem_inter_iff`). It is
   therefore killed by `ℓ^{n+1}`, and `Hom(J_W, B_n)` is torsion free
   (`eq_one_of_zpow_eq_one`). The same holds for `i' ≫ c`. Since
   `𝟙 = pr₁ ≫ ι₁ + pr₂ ≫ ι₂` on `J_W × J_{W'}`, we get `q ≫ c = 0`, and so `c = 0`
   (`Glue.cancel`).

## Verification

```sh
lake build RamanujanWeil.Arith.DeuringG7FrobCentralAxioms
```

Every audited declaration should depend only on `propext`, `Classical.choice` and `Quot.sound`.
