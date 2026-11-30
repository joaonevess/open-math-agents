import OMAReductions.R_Erdos865_erdos_865_variants_sos_R2

open Finset Filter
open scoped Asymptotics

theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R2.H1 := by
  intro h k hk
  set S : ℝ := ∑ r ∈ Icc 1 (k - 2), (4 : ℝ) ^ (k - 2 - r) with hS
  set c : ℝ := (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) with hc
  have hsum : (∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) * (4 : ℝ) ^ (k - 2) = S := by
    rw [hS, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    have hrk : r ≤ k - 2 := (Finset.mem_Icc.1 hr).2
    have h4 : (4 : ℝ) ^ (k - 2) = (4 : ℝ) ^ (k - 2 - r) * (4 : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrk]
    rw [h4, mul_comm ((4 : ℝ) ^ (k - 2 - r)), ← mul_assoc, ← mul_pow]
    norm_num
  have hcD : c * (2 * (4 : ℝ) ^ (k - 2)) = (4 : ℝ) ^ (k - 2) + S := by
    rw [hc, ← hsum]; ring
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hDpos : (0 : ℝ) < 2 * (4 : ℝ) ^ (k - 2) := by positivity
  show ((fun N : ℕ ↦ (Erdos865.f N k : ℝ)) - (fun N : ℕ ↦ c * (N : ℝ))) =o[atTop]
    (fun N : ℕ ↦ c * (N : ℝ))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set j : ℕ := ⌈1 / ε⌉₊ + 1 with hjdef
  have hj1 : 1 ≤ j := by omega
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjε : 1 ≤ (j : ℝ) * ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (j : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
    have h3 : 1 / ε * ε = 1 := by field_simp
    nlinarith
  obtain ⟨N₀, hN₀⟩ := h k hk j hj1
  filter_upwards [eventually_ge_atTop N₀] with N hN
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have h1r := (Nat.cast_le (α := ℝ)).2 h1
  have h2r := (Nat.cast_le (α := ℝ)).2 h2
  push_cast [Nat.cast_sub hj1] at h1r h2r
  rw [← hS, ← hcD] at h1r h2r
  set F : ℝ := (Erdos865.f N k : ℝ)
  set D : ℝ := 2 * (4 : ℝ) ^ (k - 2)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcN : 0 ≤ c * N := mul_nonneg hc0 hN0
  have a1 : (j : ℝ) * F ≤ ((j : ℝ) + 1) * (c * N) := by
    have : D * ((j : ℝ) * F) ≤ D * (((j : ℝ) + 1) * (c * N)) := by linarith
    exact le_of_mul_le_mul_left this hDpos
  have a2 : ((j : ℝ) - 1) * (c * N) ≤ (j : ℝ) * F := by
    have : D * (((j : ℝ) - 1) * (c * N)) ≤ D * ((j : ℝ) * F) := by linarith
    exact le_of_mul_le_mul_left this hDpos
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg hcN, abs_le]
  have hB := mul_nonneg (sub_nonneg.2 hjε) hcN
  constructor <;> nlinarith
