import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1
import Mathlib

namespace A8RZ83

open Finset

theorem Ioc_eq (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

theorem divsum (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℕ) = ∑ a ∈ Finset.Ioc 0 N, N / a := by
  have h1 : ∀ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℕ) =
      ∑ a ∈ Finset.Ioc 0 N, if a ∣ n then 1 else 0 := by
    intro n hn
    rw [ArithmeticFunction.sigma_zero_apply, Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext a
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    rw [Finset.mem_Icc] at hn
    constructor
    · rintro ⟨hd, -⟩
      have := Nat.le_of_dvd (by omega) hd
      have := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨by omega, by omega⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Ioc_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  exact Nat.Ioc_filter_dvd_card_eq_div N a

theorem hyper (N s : ℕ) (h1 : s * s ≤ N) (h2 : N < (s + 1) * (s + 1)) :
    ∑ a ∈ Finset.Ioc 0 N, N / a + s * s = 2 * ∑ a ∈ Finset.Ioc 0 s, N / a := by
  have hsN : s ≤ N := by nlinarith
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le s) hsN]
  have tail : ∑ a ∈ Finset.Ioc s N, N / a = ∑ b ∈ Finset.Ioc 0 s, (N / b - s) := by
    have e1 : ∀ a ∈ Finset.Ioc s N, N / a = ∑ b ∈ Finset.Ioc 0 s, if a * b ≤ N then 1 else 0 := by
      intro a ha
      rw [Finset.mem_Ioc] at ha
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      have hdiv : N / a ≤ s := by
        have : N / a < s + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          nlinarith
        omega
      have : (Finset.Ioc 0 s).filter (fun b => a * b ≤ N) = Finset.Ioc 0 (N / a) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        rw [Nat.le_div_iff_mul_le (by omega)]
        constructor
        · rintro ⟨⟨h0, -⟩, hb⟩; exact ⟨h0, by linarith⟩
        · rintro ⟨h0, hb⟩
          refine ⟨⟨h0, ?_⟩, by linarith⟩
          have : b ≤ N / a := (Nat.le_div_iff_mul_le (by omega)).mpr hb
          omega
      rw [this, Nat.card_Ioc]; simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [Finset.mem_Ioc] at hb
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    have : (Finset.Ioc s N).filter (fun a => a * b ≤ N) = Finset.Ioc s (N / b) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      rw [Nat.le_div_iff_mul_le (by omega)]
      constructor
      · rintro ⟨⟨h0, -⟩, ha⟩; exact ⟨h0, ha⟩
      · rintro ⟨h0, ha⟩
        exact ⟨⟨h0, by nlinarith⟩, ha⟩
    rw [this, Nat.card_Ioc]
  rw [tail]
  have hge : ∀ b ∈ Finset.Ioc 0 s, s ≤ N / b := by
    intro b hb
    rw [Finset.mem_Ioc] at hb
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hsum : ∑ b ∈ Finset.Ioc 0 s, (N / b - s) + s * s = ∑ b ∈ Finset.Ioc 0 s, N / b := by
    have : s * s = ∑ b ∈ Finset.Ioc 0 s, s := by
      rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul]; simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b hb => Nat.sub_add_cancel (hge b hb))
  omega

theorem term (N b : ℕ) (x : ℝ) (hb : 0 < b) (hN : (N : ℝ) ≤ x) (hx : x < N + 1) :
    ((N / b : ℕ) : ℝ) ≤ x * (1 / (b : ℝ)) ∧ x * (1 / (b : ℝ)) - 1 ≤ ((N / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have k1 : ((N / b : ℕ) : ℝ) * b ≤ N := by exact_mod_cast Nat.div_mul_le_self N b
  have k2 : (N : ℝ) + 1 ≤ ((N / b : ℕ) : ℝ) * b + b := by
    have := Nat.lt_div_mul_add (a := N) hb
    exact_mod_cast this
  rw [mul_one_div]
  constructor
  · rw [le_div_iff₀ hb']; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb']; linarith

end A8RZ83

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1.H2
  refine ⟨20, fun x hx => ?_⟩
  have hγ1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hsq0 := Real.sqrt_nonneg x
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hN : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    rw [hN]
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_sub, abs_neg]
    have h1 := Real.abs_log_mul_self_lt x hx hx1.le
    rw [abs_lt] at h1
    have m1 := mul_lt_mul_of_pos_left hγ1 hx
    have m2 := mul_lt_mul_of_pos_left hγ0 hx
    rw [abs_le]
    constructor <;> linarith
  set N := ⌊x⌋₊ with hNdef
  set s := ⌊Real.sqrt x⌋₊ with hsdef
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hsq1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hs1 : 1 ≤ s := Nat.le_floor (by simpa using hsq1)
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsx : (s : ℝ) ≤ Real.sqrt x := Nat.floor_le hsq0
  have hxs : Real.sqrt x < s + 1 := Nat.lt_floor_add_one _
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hss : s * s ≤ N := by
    apply Nat.le_floor
    push_cast
    nlinarith
  have hNs : N < (s + 1) * (s + 1) := by
    have : (N : ℝ) < ((s + 1) * (s + 1) : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have hyp := A8RZ83.hyper N s hss hNs
  have hdiv := A8RZ83.divsum N
  have e1 : ((∑ a ∈ Finset.Ioc 0 N, N / a : ℕ) : ℝ) + (s : ℝ) * s =
      2 * ((∑ a ∈ Finset.Ioc 0 s, N / a : ℕ) : ℝ) := by exact_mod_cast hyp
  have e2 : (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)) =
      ((∑ a ∈ Finset.Ioc 0 N, N / a : ℕ) : ℝ) := by
    rw [← hdiv]; push_cast; rfl
  rw [e2]
  push_cast at e1 ⊢
  set Q := ∑ a ∈ Finset.Ioc 0 s, ((N / a : ℕ) : ℝ) with hQ
  set H := ∑ a ∈ Finset.Ioc 0 s, (1 / (a : ℝ)) with hH
  have hQ1 : Q ≤ x * H := by
    rw [hQ, hH, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [Finset.mem_Ioc] at hb
    exact (A8RZ83.term N b x hb.1 hNx hxN).1
  have hQ2 : x * H - s ≤ Q := by
    have : x * H - s = ∑ b ∈ Finset.Ioc 0 s, (x * (1 / (b : ℝ)) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, hH, Finset.mul_sum]
      simp
    rw [this, hQ]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [Finset.mem_Ioc] at hb
    exact (A8RZ83.term N b x hb.1 hNx hxN).2
  have hHarm : H = (harmonic s : ℝ) := by
    rw [hH, harmonic_eq_sum_Icc, A8RZ83.Ioc_eq]
    push_cast
    simp
  have hγa := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
  have hγb := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
  rw [Real.eulerMascheroniSeq] at hγa
  rw [Real.eulerMascheroniSeq', if_neg (by omega)] at hγb
  rw [← hHarm] at hγa hγb
  have hspos : (0 : ℝ) < s := by linarith
  have hl1 : Real.log s ≤ Real.log (Real.sqrt x) := Real.log_le_log hspos hsx
  have hl2 : Real.log (Real.sqrt x) ≤ Real.log (s + 1) := Real.log_le_log (by linarith) hxs.le
  have hl3 : Real.log (s + 1) - Real.log s ≤ 1 / s := by
    rw [← Real.log_div (by linarith) hspos.ne']
    have := Real.log_le_sub_one_of_pos (x := (s + 1) / s) (by positivity)
    have e : ((s : ℝ) + 1) / s - 1 = 1 / s := by field_simp; ring
    linarith
  have hlsq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have hxs4 : x * (1 / (s : ℝ)) ≤ 4 * s := by
    rw [mul_one_div, div_le_iff₀ hspos]
    nlinarith
  have u1 : H - Real.eulerMascheroniConstant - Real.log (Real.sqrt x) ≤ 1 / s := by linarith
  have u2 : -(1 / (s : ℝ)) ≤ H - Real.eulerMascheroniConstant - Real.log (Real.sqrt x) := by linarith
  have u3 := mul_le_mul_of_nonneg_left u1 hx.le
  have u4 := mul_le_mul_of_nonneg_left u2 hx.le
  have hxs2 : x - s * s ≤ 2 * s + 1 := by nlinarith
  have hxs3 : (s : ℝ) * s ≤ x := by nlinarith
  have hxl : x * Real.log x = 2 * (x * Real.log (Real.sqrt x)) := by rw [hlsq]; ring
  rw [abs_le]
  constructor <;> linarith
