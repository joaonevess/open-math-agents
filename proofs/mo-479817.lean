import OMAStatements.S_mo_479817

theorem OMA.solution : type_of% @OMA.S_mo_479817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h x
    unfold OMA.S_mo_479817.quartic OMA.S_mo_479817.repeatedSquare
    constructor
    · intro hq
      have hA := sq_nonneg (x 0 - h - 2)
      have hB := sq_nonneg (h - (x (Fin.last n) - h))
      have hC : 0 ≤ ∑ i : Fin n, (x i.succ - h - (x i.castSucc - h)^2)^2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hA0 : (x 0 - h - 2)^2 = 0 := by linarith
      have hB0 : (h - (x (Fin.last n) - h))^2 = 0 := by linarith
      have hC0 : ∑ i : Fin n, (x i.succ - h - (x i.castSucc - h)^2)^2 = 0 := by linarith
      have hterm : ∀ i : Fin n, x i.succ - h = (x i.castSucc - h)^2 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hC0 i
          (Finset.mem_univ i)
        have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 this
        linarith
      have hx0 : x 0 - h = 2 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 hA0
        linarith
      have key : ∀ m : ℕ, ∀ hm : m < n + 1, x ⟨m, hm⟩ - h = 2 ^ (2 ^ m : ℕ) := by
        intro m
        induction m with
        | zero => intro hm; simpa using hx0
        | succ m ih =>
          intro hm
          have h1 := hterm ⟨m, by omega⟩
          have h2 := ih (by omega)
          have e1 : (⟨m, by omega⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
          have e2 : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := rfl
          rw [e1, e2] at h1
          rw [h1, h2, ← pow_mul]
          congr 1
      have hB' : h = x (Fin.last n) - h := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 hB0
        linarith
      have hlast := key n (by omega)
      have hl : (⟨n, by omega⟩ : Fin (n+1)) = Fin.last n := rfl
      rw [hl] at hlast
      have hh : h = 2 ^ (2 ^ n : ℕ) := by linarith
      refine ⟨hh, fun i => ?_⟩
      have := key i.val i.isLt
      simp only [Fin.eta] at this
      linarith
    · rintro ⟨hh, hx⟩
      have hx' : ∀ i : Fin (n+1), x i - h = 2 ^ (2 ^ i.val : ℕ) := fun i => by
        rw [hx i]; ring
      have h0 : x 0 - h - 2 = 0 := by
        have := hx' 0
        simp at this
        linarith
      have h1 : h - (x (Fin.last n) - h) = 0 := by
        have := hx' (Fin.last n)
        rw [Fin.val_last] at this
        linarith
      have h2 : ∀ i : Fin n, x i.succ - h - (x i.castSucc - h)^2 = 0 := by
        intro i
        rw [hx' i.succ, hx' i.castSucc, Fin.val_succ, Fin.val_castSucc, ← pow_mul, pow_succ]
        ring
      rw [h0, h1, Finset.sum_eq_zero (fun i _ => by rw [h2 i]; ring)]
      ring
  · intro n hn
    unfold OMA.S_mo_479817.repeatedSquare
    have h1 : (512 : ℕ) ≤ 2 ^ n := by
      calc (512 : ℕ) = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h2 : (10 : ℕ) ^ 100 ≤ 2 ^ 512 :=
      calc (10 : ℕ) ^ 100 = (10 ^ 50) ^ 2 := by rw [← pow_mul]
        _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left (by norm_num) 2
        _ = 2 ^ 512 := by rw [← pow_mul]
    calc (10 : ℤ) ^ 100 ≤ 2 ^ 512 := by exact_mod_cast h2
      _ ≤ 2 ^ (2 ^ n : ℕ) := pow_le_pow_right₀ (by norm_num) h1
  · intro K _ _ d b x a
    rw [← NumberField.isUnit_iff_norm]
    constructor
    · intro hu
      obtain ⟨u, hu'⟩ := hu
      obtain ⟨t, ht, huniq⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
      refine ⟨t, ?_, ?_⟩
      · simp only
        rw [← hu', ht]
      · intro t' ht'
        apply huniq
        apply Units.ext
        rw [hu']
        exact ht'
    · rintro ⟨t, ht, -⟩
      rw [ht]
      exact Units.isUnit _
