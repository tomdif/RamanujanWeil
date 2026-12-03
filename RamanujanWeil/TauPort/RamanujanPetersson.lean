import RamanujanWeil.TauPort.VoronoiPointwise.DeligneTau
import RamanujanWeil.Arith.TFinal_Deligne

/-!
# Unconditional Ramanujan–Petersson bounds for `τ(n)`

The ported `RamanujanTau.VoronoiPointwise.abs_tau_le_divisors` / `abs_tau_le_rpow` assume
`[RamanujanTau.DeligneBound]`; that instance is supplied here by
`RamanujanWeil.Arith.TFinal.deligneBound`.
-/

namespace RamanujanWeil.TauPort

/-- **Ramanujan–Petersson, divisor form**: `|τ(n)| ≤ d(n) n^{11/2}` for every `n`. -/
theorem abs_tau_le_divisors_uncond (n : ℕ) :
    |((RamanujanTau.tau n : ℤ) : ℝ)| ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (11 / 2 : ℝ) := by
  have : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact RamanujanTau.VoronoiPointwise.abs_tau_le_divisors n

/-- **Ramanujan–Petersson, `ε`-form**: `|τ(n)| ≤ C_δ n^{11/2+δ}` for every `δ > 0`. -/
theorem abs_tau_le_rpow_uncond {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, |((RamanujanTau.tau n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (11 / 2 + δ) := by
  have : RamanujanTau.DeligneBound := RamanujanWeil.Arith.TFinal.deligneBound
  exact RamanujanTau.VoronoiPointwise.abs_tau_le_rpow hδ

end RamanujanWeil.TauPort
