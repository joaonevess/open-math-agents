import OMAReductions.R_oeis_a104977_R1
import Mathlib

namespace A5A104977
open OMA.S_oeis_a104977 PowerSeries

lemma const_cf (m j : ℕ) : constantCoeff (cf m j) = 1 := by
  cases j with
  | zero => simp [cf]
  | succ j => simp [cf]

lemma cf_succ (m j : ℕ) : cf m (j + 1) = 1 + C (b m) * X * (cf (m + 1) j)⁻¹ := by
  rw [cf]

lemma inv_sub_inv_dvd {f g : PowerSeries ℚ} {n : ℕ} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (h : (X : PowerSeries ℚ) ^ n ∣ f - g) :
    (X : PowerSeries ℚ) ^ n ∣ f⁻¹ - g⁻¹ := by
  have hf' : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)
  have hg' : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hg]; exact one_ne_zero)
  have e : f⁻¹ - g⁻¹ = f⁻¹ * g⁻¹ * (g - f) := by
    linear_combination g⁻¹ * hf' - f⁻¹ * hg'
  rw [e, ← neg_sub f g, mul_neg]
  exact (Dvd.dvd.mul_left h _).neg_right

lemma stab (n : ℕ) : ∀ m k, n ≤ k → (X : PowerSeries ℚ) ^ (n + 1) ∣ cf m k - cf m n := by
  induction n with
  | zero =>
    intro m k _
    rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, const_cf, const_cf, sub_self]
  | succ n ih =>
    intro m k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := ih (m + 1) k' (by omega)
    have h2 := inv_sub_inv_dvd (const_cf (m + 1) k') (const_cf (m + 1) n) h1
    have e : cf m (k' + 1) - cf m (n + 1) =
        C (b m) * X * ((cf (m + 1) k')⁻¹ - (cf (m + 1) n)⁻¹) := by
      rw [cf_succ, cf_succ]
      generalize C (b m) = c
      generalize (cf (m + 1) k')⁻¹ = u
      generalize (cf (m + 1) n)⁻¹ = v
      ring
    rw [e, pow_succ, mul_comm ((X : PowerSeries ℚ) ^ (n + 1)) X, mul_assoc]
    exact (mul_dvd_mul_left X h2).mul_left (C (b m))

theorem h2 : ∀ n m k : ℕ, n ≤ k → PowerSeries.coeff n (cf m k) = PowerSeries.coeff n (cf m n) := by
  intro n m k hk
  have h := (PowerSeries.X_pow_dvd_iff.mp (stab n m k hk)) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h
  exact h

end A5A104977

theorem OMA.solution : OMA.R_oeis_a104977_R1.H2 := A5A104977.h2
