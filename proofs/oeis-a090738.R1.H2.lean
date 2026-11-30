import OMAReductions.R_oeis_a090738_R1

namespace A7A090738

lemma sq_mod7 (a : ℕ) : a ^ 2 % 7 ≠ 5 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (show 7 > 0 by norm_num)
  interval_cases a % 7 <;> norm_num

lemma cube_mod7 (a : ℕ) : a ^ 3 % 7 ≠ 5 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (show 7 > 0 by norm_num)
  interval_cases a % 7 <;> norm_num

lemma exp_ge_five {p e : ℕ} (he : 2 ≤ e) (h : p ^ e % 7 = 5) : 5 ≤ e := by
  have h2 : ¬ 2 ∣ e := by
    rintro ⟨k, rfl⟩
    rw [pow_mul'] at h
    exact sq_mod7 _ h
  have h3 : ¬ 3 ∣ e := by
    rintro ⟨k, rfl⟩
    rw [pow_mul'] at h
    exact cube_mod7 _ h
  omega

lemma lin_lt_pow (m : ℕ) (hm : 2 ≤ m) : 240 * m < 100 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

end A7A090738

theorem OMA.solution : OMA.R_oeis_a090738_R1.H2 := by
  intro m hm
  refine lt_of_le_of_lt (Finset.card_le_card (t := ((Finset.range (10 ^ (12 * m))) ×ˢ
      (Finset.range (240 * m))).image (fun q : ℕ × ℕ => q.1 ^ q.2)) ?_) ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hyX, hy7, p, e, hp, he, rfl⟩ := hy
    have he5 := A7A090738.exp_ge_five he hy7
    rw [Finset.mem_image]
    refine ⟨(p, e), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · have h1 : p ^ 5 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he5
      have h2 : p ^ 5 < (10 ^ (12 * m)) ^ 5 := by
        calc p ^ 5 ≤ p ^ e := h1
          _ < 10 ^ (60 * m) := hyX
          _ = (10 ^ (12 * m)) ^ 5 := by rw [← pow_mul]; ring_nf
      exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h2
    · have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h2 : 10 ^ (60 * m) ≤ 2 ^ (240 * m) := by
        calc 10 ^ (60 * m) ≤ 16 ^ (60 * m) := Nat.pow_le_pow_left (by norm_num) _
          _ = 2 ^ (240 * m) := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
      have h3 : 2 ^ e < 2 ^ (240 * m) := lt_of_le_of_lt h1 (lt_of_lt_of_le hyX h2)
      exact (pow_lt_pow_iff_right₀ (by norm_num)).mp h3
  · calc _ ≤ ((Finset.range (10 ^ (12 * m))) ×ˢ (Finset.range (240 * m))).card :=
          Finset.card_image_le
      _ = 10 ^ (12 * m) * (240 * m) := by simp
      _ < 10 ^ (12 * m) * 100 ^ m :=
          Nat.mul_lt_mul_of_pos_left (A7A090738.lin_lt_pow m hm) (by positivity)
      _ = 10 ^ (14 * m) := by
          rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          ring_nf
