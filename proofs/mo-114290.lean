import OMAStatements.S_mo_114290

namespace ZetaAux

def f (r : ℕ) (n : ℤ) : ℕ := if (r : ℤ) ≤ n % (3 * r) then 1 else 0

lemma f_periodic (r : ℕ) (n : ℤ) : f r (n + 3 * r) = f r n := by
  unfold f
  rw [Int.emod_eq_add_self_emod.symm]

def g (r : ℕ) (m : ℤ) : ℕ := ∑ k ∈ Finset.range (3 * r), f r (m + k)

lemma g_succ (r : ℕ) (m : ℤ) : g r (m + 1) = g r m := by
  unfold g
  have h1 := Finset.sum_range_succ (fun k : ℕ => f r (m + k)) (3 * r)
  have h2 := Finset.sum_range_succ' (fun k : ℕ => f r (m + k)) (3 * r)
  have h3 : f r (m + ((3 * r : ℕ) : ℤ)) = f r (m + ((0:ℕ):ℤ)) := by
    have := f_periodic r m
    simpa using this
  have h4 : ∀ k : ℕ, m + 1 + (k : ℤ) = m + ((k + 1 : ℕ) : ℤ) := by intro k; push_cast; ring
  simp only [h4]
  omega

lemma g_eq (r : ℕ) (m : ℤ) : g r m = g r 0 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [g_succ, ih]
  | pred i ih =>
    have := g_succ r (-(i:ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

lemma g_zero (r : ℕ) : g r 0 = 2 * r := by
  unfold g f
  have key : ∀ k ∈ Finset.range (3 * r),
      (if (r : ℤ) ≤ (0 + (k : ℤ)) % (3 * r) then 1 else 0) = if r ≤ k then 1 else 0 := by
    intro k hk
    have hk' : k < 3 * r := Finset.mem_range.mp hk
    have hr : 0 < (3 * (r : ℤ)) := by
      have : 0 < r := by omega
      positivity
    have h : ((0:ℤ) + k) % (3 * r) = k := by
      rw [zero_add]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk')
    rw [h]
    simp
  rw [Finset.sum_congr rfl key, ← Finset.card_filter]
  have : (Finset.range (3 * r)).filter (fun k => r ≤ k) = Finset.Ico r (3 * r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]
  omega

lemma emod_cases (x L : ℤ) (hL : 0 < L) (hx0 : 0 ≤ x) (hx : x < 2 * L) :
    (x % L = x ∧ x < L) ∨ (x % L = x - L ∧ L ≤ x) := by
  by_cases h : x < L
  · left; exact ⟨Int.emod_eq_of_lt hx0 h, h⟩
  · right
    refine ⟨?_, by omega⟩
    have : x = (x - L) + L := by ring
    conv_lhs => rw [this, Int.emod_eq_add_self_emod.symm]
    exact Int.emod_eq_of_lt (by omega) (by omega)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  refine ⟨{n : ℤ | (r:ℤ) ≤ n % (3 * r)}, ?_, ?_⟩
  · intro m
    have h := ZetaAux.g_eq r m
    rw [ZetaAux.g_zero] at h
    rw [← h]
    unfold ZetaAux.g ZetaAux.f
    rw [Finset.card_filter]
    have hI : Finset.Ico m (m + 3 * (r:ℤ)) = (Finset.range (3 * r)).image (fun k : ℕ => m + (k:ℤ)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        refine ⟨(x - m).toNat, ?_, ?_⟩ <;> omega
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hI, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k _
      simp
    · intro a _ b _ hab
      have : (a:ℤ) = b := by simpa using hab
      exact_mod_cast this
  · rintro n ⟨h1, h2, h3⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 h3
    set L : ℤ := 3 * (r:ℤ) with hL
    have hL0 : 0 < L := by omega
    have ht0 : 0 ≤ n % L := Int.emod_nonneg _ (by omega)
    have ht1 : n % L < L := Int.emod_lt_of_pos _ hL0
    have e1 : (n + r) % L = (n % L + r) % L := by rw [Int.emod_add_emod]
    have e2 : (n + 2 * r) % L = (n % L + 2 * r) % L := by rw [Int.emod_add_emod]
    rw [e1] at h2
    rw [e2] at h3
    rcases ZetaAux.emod_cases (n % L + r) L hL0 (by omega) (by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases ZetaAux.emod_cases (n % L + 2 * r) L hL0 (by omega) (by omega) with ⟨c, d⟩ | ⟨c, d⟩ <;>
    omega
