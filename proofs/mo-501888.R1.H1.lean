import OMAReductions.R_mo_501888_R1

namespace A9M501

/-- The low base-5 digit strings in {0,4} of length j that solve u*v+1 = 0 mod 5^j. -/
def surv (u : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => ((surv u j).flatMap (fun v => [v, v + 4 * 5 ^ j])).filter
      (fun w => (u * w + 1) % 5 ^ (j + 1) == 0)

theorem surv_sound (u : ℕ) (b : ℕ → ℕ) (hb : ∀ t, b t = 0 ∨ b t = 4) :
    ∀ j, 5 ^ j ∣ u * (∑ t ∈ Finset.range j, b t * 5 ^ t) + 1 →
      (∑ t ∈ Finset.range j, b t * 5 ^ t) ∈ surv u j := by
  intro j
  induction j with
  | zero => intro _; simp [surv]
  | succ j ih =>
    intro hdvd
    rw [Finset.sum_range_succ] at hdvd ⊢
    set v := ∑ t ∈ Finset.range j, b t * 5 ^ t
    have h1 : 5 ^ j ∣ u * v + 1 := by
      have h2 : 5 ^ j ∣ u * (v + b j * 5 ^ j) + 1 :=
        (pow_dvd_pow 5 (Nat.le_succ j)).trans hdvd
      have h3 : u * (v + b j * 5 ^ j) + 1 = (u * v + 1) + (u * b j) * 5 ^ j := by ring
      rw [h3] at h2
      exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp h2
    have hv := ih h1
    simp only [surv, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨v, hv, ?_⟩, ?_⟩
    · rcases hb j with h | h <;> simp [h]
    · simpa [Nat.dvd_iff_mod_eq_zero] using hdvd

def ok (n : ℕ) : Bool :=
  surv (n ^ 2) 10 == [] && (List.range 10).all (fun N => N == 0 ||
    (surv (n ^ 2) N).all (fun v => n ^ 2 * v + 1 != 5 ^ N))

theorem table : (List.range' 2 999).all ok = true := by decide +kernel

theorem solve : OMA.R_mo_501888_R1.H1 := by
  intro N n a hN hn2 hn hA heq
  have hok : ok n = true := by
    have := List.all_eq_true.mp table n (List.mem_range'_1.mpr ⟨hn2, by omega⟩)
    exact this
  set b : ℕ → ℕ := fun t => if t < N then a (N - t) else 0 with hbdef
  have hb : ∀ t, b t = 0 ∨ b t = 4 := by
    intro t
    simp only [hbdef]
    split_ifs with h
    · exact hA (N - t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact Or.inl rfl
  have hT : ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) = ∑ t ∈ Finset.range N, b t * 5 ^ t := by
    apply Finset.sum_bij' (fun i _ => N - i) (fun t _ => N - t)
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro t ht; rw [Finset.mem_range] at ht; omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      simp only [hbdef]
      rw [if_pos (by omega), show N - (N - i) = i by omega]
  rw [hT] at heq
  set T := ∑ t ∈ Finset.range N, b t * 5 ^ t with hTdef
  have h5 : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have heq' : n ^ 2 * T + 1 = 5 ^ N := by omega
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨hK, hsmall⟩ := hok
  rcases Nat.lt_or_ge N 10 with hN10 | hN10
  · have hmem : T ∈ surv (n ^ 2) N := surv_sound (n ^ 2) b hb N (by rw [heq'])
    rcases hsmall N hN10 with h0 | h1
    · omega
    · exact h1 T hmem heq'
  · obtain ⟨m, rfl⟩ : ∃ m, N = 10 + m := ⟨N - 10, by omega⟩
    rw [hTdef, Finset.sum_range_add] at heq'
    set low := ∑ t ∈ Finset.range 10, b t * 5 ^ t
    have hhigh : ∑ t ∈ Finset.range m, b (10 + t) * 5 ^ (10 + t) =
        5 ^ 10 * ∑ t ∈ Finset.range m, b (10 + t) * 5 ^ t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_add]; ring
    rw [hhigh] at heq'
    have hd : 5 ^ 10 ∣ n ^ 2 * low + 1 := by
      have e1 : 5 ^ 10 ∣ 5 ^ (10 + m) := pow_dvd_pow 5 (by omega)
      rw [← heq'] at e1
      have e2 : n ^ 2 * (low + 5 ^ 10 * ∑ t ∈ Finset.range m, b (10 + t) * 5 ^ t) + 1 =
          (n ^ 2 * low + 1) + 5 ^ 10 * (n ^ 2 * ∑ t ∈ Finset.range m, b (10 + t) * 5 ^ t) := by
        ring
      rw [e2] at e1
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp e1
    have hmem := surv_sound (n ^ 2) b hb 10 hd
    rw [hK] at hmem
    simp at hmem

end A9M501

theorem OMA.solution : OMA.R_mo_501888_R1.H1 := A9M501.solve
