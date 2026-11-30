import OMAReductions.R_oeis_a066023_R2

namespace A9A066023

/-- The test for one candidate `m = r + j * (n + 1)`. -/
def okM (n N r j : ℕ) : Bool :=
  decide (r + j * (n + 1) ≤ n) || decide (n ^ 3 ≤ r + j * (n + 1)) ||
    ((r + j * (n + 1)) ^ 7 + 1) % N != 0

theorem okM_spec (n N r j : ℕ) (h : okM n N r j = true) :
    r + j * (n + 1) ≤ n ∨ n ^ 3 ≤ r + j * (n + 1) ∨ ((r + j * (n + 1)) ^ 7 + 1) % N ≠ 0 := by
  simp only [okM, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Checks `j = s + i` for `i < len`. -/
def chkB (n N r s : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => okM n N r (s + i) && chkB n N r s i

theorem chkB_spec (n N r s : ℕ) : ∀ len, chkB n N r s len = true → ∀ i, i < len →
    okM n N r (s + i) = true := by
  intro len
  induction len with
  | zero => intro _ i hi; omega
  | succ len ih =>
    intro h i hi
    simp only [chkB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h.2 i h1
    · subst h1
      exact h.1

/-- Checks every `j < 64 * B`, in blocks of 64. -/
def chkBs (n N r : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => chkB n N r (64 * b) 64 && chkBs n N r b

theorem chkBs_spec (n N r : ℕ) : ∀ B, chkBs n N r B = true → ∀ j, j < 64 * B →
    okM n N r j = true := by
  intro B
  induction B with
  | zero => intro _ j hj; omega
  | succ B ih =>
    intro h j hj
    simp only [chkBs, Bool.and_eq_true] at h
    by_cases hjB : j < 64 * B
    · exact ih h.2 j hjB
    · have := chkB_spec n N r (64 * B) 64 h.1 (j - 64 * B) (by omega)
      rwa [show 64 * B + (j - 64 * B) = j by omega] at this

/-- Checks every residue `r < R`. -/
def chkR (n : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => ((r ^ 7 + 1) % (n + 1) != 0 || chkBs n (n ^ 7 + 1) r (n ^ 3 / (n + 1) / 64 + 1))
      && chkR n r

theorem chkR_spec (n : ℕ) : ∀ R, chkR n R = true → ∀ r, r < R → (r ^ 7 + 1) % (n + 1) = 0 →
    chkBs n (n ^ 7 + 1) r (n ^ 3 / (n + 1) / 64 + 1) = true := by
  intro R
  induction R with
  | zero => intro _ r hr; omega
  | succ R ih =>
    intro h r hr hroot
    simp only [chkR, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h1 | h1
    · exact ih h.2 r h1 hroot
    · subst h1
      rcases h.1 with h2 | h2
      · exact absurd hroot h2
      · exact h2

def chkN : ℕ → Bool
  | 0 => true
  | n + 1 => chkR n (n + 1) && chkN n

theorem chkN_spec : ∀ K, chkN K = true → ∀ n, n < K → chkR n (n + 1) = true := by
  intro K
  induction K with
  | zero => intro _ n hn; omega
  | succ K ih =>
    intro h n hn
    simp only [chkN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | h1
    · exact ih h.2 n h1
    · subst h1
      exact h.1

theorem no_div (n : ℕ) (hR : chkR n (n + 1) = true) (m : ℕ) (h1 : n < m) (h2 : m < n ^ 3) :
    ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1) := by
  intro hd
  have hn1 : n + 1 ∣ n ^ 7 + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow n 1 (by decide : Odd 7)
    simpa using this
  have hm1 : n + 1 ∣ m ^ 7 + 1 := hn1.trans hd
  have hdm := Nat.div_add_mod m (n + 1)
  generalize hr : m % (n + 1) = r at hdm
  generalize hj : m / (n + 1) = j at hdm
  have hmr : m = r + j * (n + 1) := by rw [mul_comm] at hdm; omega
  have hrl : r < n + 1 := by rw [← hr]; exact Nat.mod_lt _ (by omega)
  have hroot : (r ^ 7 + 1) % (n + 1) = 0 := by
    have hmod : (m ^ 7 + 1) % (n + 1) = (r ^ 7 + 1) % (n + 1) := by
      rw [← hr, Nat.add_mod, Nat.pow_mod]
      conv_rhs => rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    rw [← hmod]
    exact Nat.mod_eq_zero_of_dvd hm1
  have hM := chkR_spec n (n + 1) hR r hrl hroot
  have hjle : j * (n + 1) ≤ n ^ 3 := by omega
  have hj3 : j ≤ n ^ 3 / (n + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hjle
  have hjB : j < 64 * (n ^ 3 / (n + 1) / 64 + 1) := by omega
  rcases okM_spec n _ r j (chkBs_spec n _ r _ hM j hjB) with h | h | h
  · omega
  · omega
  · apply h
    rw [← hmr]
    exact Nat.mod_eq_zero_of_dvd hd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkN_ok : chkN 51 = true := by decide +kernel

end A9A066023

theorem OMA.solution : OMA.R_oeis_a066023_R2.H1 := by
  unfold OMA.R_oeis_a066023_R2.H1
  intro n hn hn50 m h1 h2
  exact A9A066023.no_div n (A9A066023.chkN_spec 51 A9A066023.chkN_ok n (by omega)) m h1 h2
