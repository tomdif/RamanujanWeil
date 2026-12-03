import RamanujanWeil.Arith.TFinal_Deligne
import RamanujanWeil.TauPort.HafnerFinal.Deligne
import RamanujanWeil.TauPort.HafnerFinal.Main
import RamanujanWeil.TauPort.WienerIkehara.Main
import RamanujanWeil.TauPort.VoronoiPointwise.Main
import RamanujanWeil.TauPort.VoronoiPointwise.Corollaries
import RamanujanWeil.TauPort.SelbergCoeffs.Global
import RamanujanWeil.TauPort.SelbergCoeffs3.SelbergTwoSided
import RamanujanWeil.TauPort.QFProof5.Main
import RamanujanWeil.TauPort.EigenformEdge.PNTEigen
import RamanujanWeil.TauPort.TauPNT.Signs
import RamanujanWeil.TauPort.TauSignsQuant.Proportion

/-!
# Consequences of Deligne's bound, unconditionally

RamanujanTau proves these results under the hypothesis `[RamanujanTau.DeligneBound]`
(`τ(p)² ≤ 4p¹¹` at every prime). Their modules are ported here (`RamanujanWeil.TauPort.*`), and
the hypothesis is discharged by `RamanujanWeil.Arith.TFinal.deligneBound`. Each theorem below has
the same statement as its conditional source, stated in the source's namespace with the source's
`open`s, and carries the suffix `_uncond`.

* `HafnerFinal.tauL_positive_proportion_uncond`: **Hafner's theorem for `L(Δ,s)`**. A positive
  proportion of the nontrivial zeros lie on the critical line `Re s = 6`.
* `WienerIkehara.tau_PNT_uncond`, `tau_PNT_tau_uncond`, `EigenformEdge.tau_PNT_recovered_uncond`:
  the prime number theorem for `τ`, `∑_{p<N} τ(p) log p = o(N^{13/2})`.
* `TauPNT.tau_prime_sign_changes_uncond`: `τ(p) > 0` and `τ(p) < 0` for infinitely many primes;
  `TauSignsQuant.tau_{pos,neg}_{mass,count}_uncond`: both signs carry `≥ N/12` of the
  logarithmic prime mass below `N`.
* `VoronoiPointwise.tau_partial_sum_35_6_uncond`: `∑_{n≤x} τ(n) ≪ x^{35/6+ε}`; also the
  pointwise truncated Voronoi formula and the short-interval bound.
* `SelbergCoeffs.abs_alpha_le_one_uncond`, `SelbergCoeffs3.selberg_two_sided_uncond`,
  `QFProof5.mv2_uncond`: Selberg's coefficients of `L(Δ,s)^{−1/2}`, his two-sided lemma, and
  Hafner's mollified second moment.
-/

namespace RamanujanTau.HafnerFinal
open Complex RamanujanTau.HeckeL

/-- **Hafner's theorem for `Δ`, unconditionally**: a positive proportion of the nontrivial zeros
of `L(Δ,s)` lie on `Re s = 6`. -/
theorem tauL_positive_proportion_uncond :
    ∃ c T₀ : ℝ, 0 < c ∧ ∀ T : ℝ, T₀ ≤ T → ∃ S : Finset ℝ,
      (∀ γ ∈ S, 0 < γ ∧ γ ≤ 3 * T ∧ tauL (6 + γ * I) = 0) ∧
        c * (ZeroCount.zeroCount (3 * T) : ℝ) ≤ S.card := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tauL_positive_proportion_deligne

end RamanujanTau.HafnerFinal

namespace RamanujanTau.WienerIkehara
open Filter Topology LSeries RamanujanTau.WI

/-- **PNT for `τ`, normalized**: `∑_{p<N} λ(p) log p = o(N)`, `λ(p) = τ(p)p^{−11/2}`. -/
theorem tau_PNT_uncond :
    Tendsto (fun N : ℕ => (∑ p ∈ Finset.range N with p.Prime,
      RamanujanTau.EdgeNonvanishing.lam p * Real.log p) / N) atTop (𝓝 0) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_PNT_deligne

/-- **PNT for `τ`**: `∑_{p<N} τ(p) log p = o(N^{13/2})`. -/
theorem tau_PNT_tau_uncond :
    Tendsto (fun N : ℕ => (∑ p ∈ Finset.range N with p.Prime, ((RamanujanTau.tau p : ℤ) : ℝ) *
      Real.log p) / (N : ℝ) ^ (13 / 2 : ℝ)) atTop (𝓝 0) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_PNT_tau_deligne

end RamanujanTau.WienerIkehara

namespace RamanujanTau.EigenformEdge
open Complex Filter Topology

/-- **PNT for `τ`** via the eigenform edge route. -/
theorem tau_PNT_recovered_uncond :
    Tendsto (fun N : ℕ => (∑ p ∈ Finset.range N with p.Prime, ((tau p : ℤ) : ℝ) * Real.log p) /
      (N : ℝ) ^ (13 / 2 : ℝ)) atTop (𝓝 0) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_PNT_recovered

end RamanujanTau.EigenformEdge

namespace RamanujanTau.TauPNT
open Complex Filter Topology LSeries RamanujanTau.EdgeNonvanishing RamanujanTau.HeckeL

/-- **Sign changes of `τ(p)`**: `τ(p) > 0` and `τ(p) < 0` for infinitely many primes. -/
theorem tau_prime_sign_changes_uncond :
    (∀ N : ℕ, ∃ p, N ≤ p ∧ p.Prime ∧ 0 < tau p) ∧ (∀ N : ℕ, ∃ p, N ≤ p ∧ p.Prime ∧ tau p < 0) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_prime_sign_changes

end RamanujanTau.TauPNT

namespace RamanujanTau.TauSignsQuant
open Filter Topology RamanujanTau.EdgeNonvanishing RamanujanTau.TauPNT RamanujanTau.TauPNTUncond

theorem tau_pos_mass_uncond : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) / 12 ≤ ∑ p ∈ Finset.range N with (p.Prime ∧ 0 < tau p), Real.log p := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_pos_mass_deligne

theorem tau_neg_mass_uncond : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) / 12 ≤ ∑ p ∈ Finset.range N with (p.Prime ∧ tau p < 0), Real.log p := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_neg_mass_deligne

theorem tau_pos_count_uncond : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) / 12 ≤ ((Finset.range N).filter (fun p => p.Prime ∧ 0 < tau p)).card * Real.log N := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_pos_count_deligne

theorem tau_neg_count_uncond : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) / 12 ≤ ((Finset.range N).filter (fun p => p.Prime ∧ tau p < 0)).card * Real.log N := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_neg_count_deligne

end RamanujanTau.TauSignsQuant

namespace RamanujanTau.VoronoiPointwise
open Real RamanujanTau.VoronoiTrunc

/-- `∑_{n≤x} τ(n) ≪ x^{35/6+ε}`. -/
theorem tau_partial_sum_35_6_uncond {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (tau n : ℝ)| ≤ C * x ^ ((35 : ℝ) / 6 + ε) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_partial_sum_35_6 hε

/-- Pointwise truncated Voronoi formula with error `x^{6+ε} N^{−1/2}`. -/
theorem tau_voronoi_pointwise_uncond {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x ^ ((1 : ℝ) / 3) →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (tau n : ℝ) -
          x ^ (23 / 4 : ℝ) / (π * √2) * ∑ n ∈ Finset.Icc 1 N,
            (tau n : ℝ) * (n : ℝ) ^ (-(25 / 4) : ℝ) * Real.cos (4 * π * √((n : ℝ) * x) - π / 4)| ≤
        C * (x ^ (6 + ε) * (N : ℝ) ^ (-(1 / 2) : ℝ)) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact tau_voronoi_pointwise_deligne hε

/-- Short sums: `∑_{x<n≤x+H} |τ(n)| ≪ (H+1)(x+H)^{11/2+δ}`. -/
theorem short_uncond {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x H : ℝ, 0 ≤ x → 0 ≤ H →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, |((tau n : ℤ) : ℝ)| ≤ C * ((H + 1) * (x + H) ^ (11 / 2 + δ)) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact short_deligne hδ

end RamanujanTau.VoronoiPointwise

namespace RamanujanTau.SelbergCoeffs
open Finset ArithmeticFunction

/-- Selberg's coefficients of `L(Δ,s)^{−1/2}` satisfy `|α(n)| ≤ 1`. -/
theorem abs_alpha_le_one_uncond (n : ℕ) : |alpha n| ≤ 1 := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact abs_alpha_le_one n

end RamanujanTau.SelbergCoeffs

namespace RamanujanTau.SelbergCoeffs3
open Finset ArithmeticFunction RamanujanTau.SelbergCoeffs

/-- Selberg's two-sided lemma: `∑_{n≤N} α(n)²/n ≍ (log N)^{1/4}`. -/
theorem selberg_two_sided_uncond : ∃ c C : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    c * Real.log N ^ (1 / 4 : ℝ) ≤ ∑ n ∈ Ioc 0 N, alpha n ^ 2 / n ∧
      ∑ n ∈ Ioc 0 N, alpha n ^ 2 / n ≤ C * Real.log N ^ (1 / 4 : ℝ) := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact selberg_two_sided

end RamanujanTau.SelbergCoeffs3

namespace RamanujanTau.QFProof5
open RamanujanTau.QFProof RamanujanTau.QFProof3 Complex
open RamanujanTau.HafnerProportion RamanujanTau.HeckeL RamanujanTau.SelbergCoeffs

/-- Hafner's mollified second moment for Selberg's mollifier, `θ ≤ 1/81600`. -/
theorem mv2_uncond {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 81600) :
    ∃ B T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (∫ u in T..(3 * T), ‖tauL (6 + u * I) * Mc (bSel ⌊T ^ θ⌋₊) ⌊T ^ θ⌋₊ (6 + u * I) ^ 2‖ ^ 2) ≤
        B * T := by
  haveI : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact mv2_deligne hθ0 hθ

end RamanujanTau.QFProof5
