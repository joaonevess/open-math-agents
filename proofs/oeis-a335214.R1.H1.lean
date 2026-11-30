import OMAReductions.R_oeis_a335214_R1

namespace A9F335214

open OMA.S_oeis_a335214

/-- Repunits: `R k` is the number written with `k` ones. -/
def R : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * R k + 1

lemma R_succ (k : ℕ) : R (k + 1) = 10 * R k + 1 := rfl

lemma R_pos (k : ℕ) : 1 ≤ R (k + 1) := by
  rw [R_succ]
  omega

lemma digR : ∀ k, ∀ x ∈ Nat.digits 10 (R k), x = 1
  | 0 => by simp [R]
  | k + 1 => by
    intro x hx
    rw [R_succ, Nat.digits_def' (by norm_num) (by omega)] at hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]
      omega
    · exact digR k x (by rwa [show (10 * R k + 1) / 10 = R k by omega] at h)

def f (i : ℕ) : ℕ := R (i + 2)

lemma f_lt (i : ℕ) : f i < f (i + 1) := by
  show R (i + 2) < R (i + 2 + 1)
  rw [R_succ (i + 2)]
  have := R_pos (i + 1)
  omega

lemma rem_f (i : ℕ) : rem f i = 1 := by
  have h := f_lt i
  unfold rem
  rw [max_eq_right h.le, min_eq_left h.le]
  show R (i + 2 + 1) % R (i + 2) = 1
  have h11 : 2 ≤ R (i + 2) := by
    rw [R_succ (i + 1)]
    have := R_pos i
    omega
  rw [R_succ (i + 2), show 10 * R (i + 2) + 1 = 1 + R (i + 2) * 10 by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma dig_ones (r : ℕ) (hr : r ≠ 0) (h : ∀ x ∈ Nat.digits 10 r, x = 1) : ∀ x ∈ dig r, x = 1 := by
  intro x hx
  unfold dig at hx
  rw [if_neg hr, List.mem_reverse] at hx
  exact h x hx

lemma hf (N : ℕ) : ∀ x ∈ digitStr f N, x = 1 := by
  intro x hx
  unfold digitStr at hx
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hx
  have := R_pos (i + 1)
  exact dig_ones (f i) (by show R (i + 1 + 1) ≠ 0; omega) (digR (i + 2)) x hi

lemma hr (M : ℕ) : ∀ x ∈ digitStr (rem f) M, x = 1 := by
  intro x hx
  unfold digitStr at hx
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hx
  rw [rem_f] at hi
  exact dig_ones 1 (by norm_num) (by norm_num) x hi

lemma ones (l : List ℕ) (h : ∀ x ∈ l, x = 1) : l = List.replicate l.length 1 :=
  List.eq_replicate_iff.2 ⟨rfl, h⟩

lemma valid : Valid f := by
  refine ⟨fun i => ?_, (strictMono_nat_of_lt_succ f_lt).injective, ?_⟩
  · have := R_pos (i + 1)
    show 0 < R (i + 1 + 1)
    omega
  · intro N M
    have e1 := ones _ (hf N)
    have e2 := ones _ (hr M)
    generalize (digitStr f N).length = a at e1
    generalize (digitStr (rem f) M).length = b at e2
    rw [e1, e2]
    rcases le_total a b with h | h
    · left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [List.replicate_add]
      exact List.prefix_append _ _
    · right
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [List.replicate_add]
      exact List.prefix_append _ _

end A9F335214

theorem OMA.solution : OMA.R_oeis_a335214_R1.H1 := ⟨A9F335214.f, A9F335214.valid⟩
