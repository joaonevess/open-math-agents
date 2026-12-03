import OMAStatements.S_arxiv_2108_13284

namespace ZetaAux2108

open Real

noncomputable def S (n : ℕ) (c : ℕ → ℤˣ) : ℝ :=
  ∑ k ∈ Finset.range (n / 4), ((c k : ℤ) : ℝ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)

lemma M_le (n : ℕ) (c : ℕ → ℤˣ) : OMA.S_arxiv_2108_13284.M n ≤ |S n c| := by
  unfold OMA.S_arxiv_2108_13284.M S
  have h := Finset.inf'_le (s := (Finset.univ : Finset (Fin (n / 4) → ℤˣ)))
    (fun b : Fin (n / 4) → ℤˣ =>
      |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)|)
    (Finset.mem_univ (fun k : Fin (n / 4) => c k))
  refine h.trans (le_of_eq ?_)
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ((c k : ℤ) : ℝ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)) (n / 4)

lemma M_eq (n : ℕ) : ∃ c : ℕ → ℤˣ, OMA.S_arxiv_2108_13284.M n = |S n c| := by
  unfold OMA.S_arxiv_2108_13284.M
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin (n / 4) → ℤˣ)))
    Finset.univ_nonempty
    (fun b : Fin (n / 4) → ℤˣ =>
      |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)|)
  refine ⟨fun k => if h : k < n / 4 then b ⟨k, h⟩ else 1, ?_⟩
  rw [hb]
  unfold S
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (((if h : k < n / 4 then b ⟨k, h⟩ else 1 : ℤˣ) : ℤ) : ℝ) *
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)) (n / 4)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [k.2]

lemma sum4 (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (4 * m), f j =
      ∑ k ∈ Finset.range m, (f (4 * k) + f (4 * k + 1) + f (4 * k + 2) + f (4 * k + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    ring

lemma trig4 (α x : ℝ) :
    4 * Real.sin α * Real.sin (2 * α) * Real.sin x =
      Real.sin (x + α) + Real.sin (x - α) - Real.sin (x + 3 * α) - Real.sin (x - 3 * α) := by
  rw [Real.sin_add, Real.sin_sub, Real.sin_add (x) (3 * α), Real.sin_sub x (3 * α),
    Real.cos_three_mul, Real.sin_two_mul]
  linear_combination (8 * Real.sin x * Real.cos α) * (Real.sin_sq_add_cos_sq α)

lemma block (α : ℝ) (k : ℕ) (u : ℝ) :
    u * (-1) * Real.sin ((2 * ((4 * k : ℕ) : ℝ) + 1) * α)
      + u * 1 * Real.sin ((2 * ((4 * k + 1 : ℕ) : ℝ) + 1) * α)
      + u * 1 * Real.sin ((2 * ((4 * k + 2 : ℕ) : ℝ) + 1) * α)
      + u * (-1) * Real.sin ((2 * ((4 * k + 3 : ℕ) : ℝ) + 1) * α)
    = 4 * Real.sin α * Real.sin (2 * α) * (u * Real.sin ((2 * (k : ℝ) + 1) * (4 * α))) := by
  have h := trig4 α ((2 * (k : ℝ) + 1) * (4 * α))
  have e1 : (2 * ((4 * k : ℕ) : ℝ) + 1) * α = (2 * (k : ℝ) + 1) * (4 * α) - 3 * α := by
    push_cast; ring
  have e2 : (2 * ((4 * k + 1 : ℕ) : ℝ) + 1) * α = (2 * (k : ℝ) + 1) * (4 * α) - α := by
    push_cast; ring
  have e3 : (2 * ((4 * k + 2 : ℕ) : ℝ) + 1) * α = (2 * (k : ℝ) + 1) * (4 * α) + α := by
    push_cast; ring
  have e4 : (2 * ((4 * k + 3 : ℕ) : ℝ) + 1) * α = (2 * (k : ℝ) + 1) * (4 * α) + 3 * α := by
    push_cast; ring
  rw [e1, e2, e3, e4]
  linear_combination (-u) * h


lemma stepA (m : ℕ) (hm : 0 < m) :
    OMA.S_arxiv_2108_13284.M (16 * m) ≤ OMA.S_arxiv_2108_13284.M (4 * m) *
      (4 * Real.sin (Real.pi / (16 * (m : ℝ))) * Real.sin (Real.pi / (8 * (m : ℝ)))) := by
  obtain ⟨c, hc⟩ := M_eq (4 * m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set α : ℝ := Real.pi / (16 * (m : ℝ)) with hα
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα1 : α < Real.pi / 2 := by
    rw [hα, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hs1 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_pos])
  have hs2 : 0 ≤ Real.sin (2 * α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h8 : Real.pi / (8 * (m : ℝ)) = 2 * α := by rw [hα]; field_simp; ring
  have hfour : Real.pi / (4 * (m : ℝ)) = 4 * α := by rw [hα]; field_simp; ring
  let eps : ℕ → ℤˣ := fun j => if j % 4 = 0 ∨ j % 4 = 3 then -1 else 1
  let c' : ℕ → ℤˣ := fun j => c (j / 4) * eps j
  have hkey : S (16 * m) c' = 4 * Real.sin α * Real.sin (2 * α) * S (4 * m) c := by
    have h1 : 16 * m / 4 = 4 * m := by omega
    have h2 : 4 * m / 4 = m := by omega
    unfold S
    rw [h1, h2, sum4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e0 : eps (4 * k) = -1 := by
      have : (4 * k) % 4 = 0 := by omega
      simp [eps, this]
    have e1 : eps (4 * k + 1) = 1 := by
      have : (4 * k + 1) % 4 = 1 := by omega
      simp [eps, this]
    have e2 : eps (4 * k + 2) = 1 := by
      have : (4 * k + 2) % 4 = 2 := by omega
      simp [eps, this]
    have e3 : eps (4 * k + 3) = -1 := by
      have : (4 * k + 3) % 4 = 3 := by omega
      simp [eps, this]
    have d0 : (4 * k) / 4 = k := by omega
    have d1 : (4 * k + 1) / 4 = k := by omega
    have d2 : (4 * k + 2) / 4 = k := by omega
    have d3 : (4 * k + 3) / 4 = k := by omega
    have hang : ∀ j : ℕ, (2 * (j : ℝ) + 1) * Real.pi / ((16 * m : ℕ) : ℝ) =
        (2 * (j : ℝ) + 1) * α := by
      intro j; rw [hα]; push_cast; ring
    have hang2 : (2 * (k : ℝ) + 1) * Real.pi / ((4 * m : ℕ) : ℝ) = (2 * (k : ℝ) + 1) * (4 * α) := by
      rw [← hfour]; push_cast; ring
    simp only [c', hang, hang2, d0, d1, d2, d3, e0, e1, e2, e3, Units.val_mul, Units.val_neg,
      Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
    have := block α k ((c k : ℤ) : ℝ)
    linear_combination this
  have hpos : 0 ≤ 4 * Real.sin α * Real.sin (2 * α) := by positivity
  calc OMA.S_arxiv_2108_13284.M (16 * m) ≤ |S (16 * m) c'| := M_le _ _
    _ = 4 * Real.sin α * Real.sin (2 * α) * |S (4 * m) c| := by
        rw [hkey, abs_mul, abs_of_nonneg hpos]
    _ = _ := by rw [hc, h8]; ring


lemma part1 (s : ℕ) (hs : 2 ≤ s) :
    OMA.S_arxiv_2108_13284.M (4 * 2 ^ s) ≤
      OMA.S_arxiv_2108_13284.M (2 ^ s) *
        (4 * Real.sin (Real.pi / (4 * 2 ^ s)) * Real.sin (Real.pi / (2 * 2 ^ s))) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have e1 : 4 * 2 ^ (t + 2) = 16 * 2 ^ t := by ring
  have e2 : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
  rw [e1, e2]
  have h := stepA (2 ^ t) (by positivity)
  push_cast at h
  have r1 : (4 : ℝ) * 2 ^ (t + 2) = 16 * 2 ^ t := by ring
  have r2 : (2 : ℝ) * 2 ^ (t + 2) = 8 * 2 ^ t := by ring
  rw [r1, r2]
  exact h

lemma hS4 : S 4 (fun _ => 1) = Real.sin (Real.pi / 4) := by
  unfold S
  have : (4 : ℕ) / 4 = 1 := by norm_num
  rw [this, Finset.sum_range_one]
  simp only [Units.val_one, Int.cast_one, one_mul]
  congr 1
  push_cast
  ring

lemma hS8 : S 8 (fun k => if k = 0 then -1 else 1) =
    Real.sin (3 * Real.pi / 8) - Real.sin (Real.pi / 8) := by
  unfold S
  have : (8 : ℕ) / 4 = 2 := by norm_num
  rw [this]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, one_ne_zero,
    if_false, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Nat.cast_zero,
    Nat.cast_one, one_mul, neg_mul]
  have e1 : (2 * (0 : ℝ) + 1) * Real.pi / ((8 : ℕ) : ℝ) = Real.pi / 8 := by push_cast; ring
  have e2 : (2 * (1 : ℝ) + 1) * Real.pi / ((8 : ℕ) : ℝ) = 3 * Real.pi / 8 := by push_cast; ring
  rw [e1, e2]
  ring

lemma base2 : OMA.S_arxiv_2108_13284.M (2 ^ 2) ≤
    2 ^ (2 - 2) * ∏ k ∈ Finset.Icc 1 2, Real.sin (Real.pi / 2 ^ k) := by
  have h := M_le 4 (fun _ => 1)
  rw [hS4, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos]))] at h
  have e : Finset.Icc 1 2 = {1, 2} := by decide
  rw [e, Finset.prod_pair (by norm_num)]
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [e4]
  have : (2 : ℝ) ^ (2 - 2) * (Real.sin (Real.pi / 2 ^ 1) * Real.sin (Real.pi / 2 ^ 2)) =
      Real.sin (Real.pi / 4) := by
    norm_num
  rw [this]
  exact h

lemma base3 : OMA.S_arxiv_2108_13284.M (2 ^ 3) ≤
    2 ^ (3 - 2) * ∏ k ∈ Finset.Icc 1 3, Real.sin (Real.pi / 2 ^ k) := by
  have h := M_le 8 (fun k => if k = 0 then -1 else 1)
  rw [hS8] at h
  have hid : Real.sin (3 * Real.pi / 8) - Real.sin (Real.pi / 8) =
      2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 4) := by
    rw [Real.sin_sub_sin]
    have a : (3 * Real.pi / 8 - Real.pi / 8) / 2 = Real.pi / 8 := by ring
    have b : (3 * Real.pi / 8 + Real.pi / 8) / 2 = Real.pi / 4 := by ring
    rw [a, b]
  have hpos : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  rw [hid, abs_of_nonneg (by positivity)] at h
  have e : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [e, Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
  have e8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  rw [e8]
  refine h.trans (le_of_eq ?_)
  have h1 : Real.sin (Real.pi / 2 ^ 1) = 1 := by norm_num
  have h2 : Real.sin (Real.pi / 2 ^ 2) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; norm_num
  have h3 : Real.sin (Real.pi / 2 ^ 3) = Real.sin (Real.pi / 8) := by norm_num
  rw [h1, h2, h3]
  norm_num
  ring


lemma part2 (s : ℕ) (hs : 2 ≤ s) :
    OMA.S_arxiv_2108_13284.M (2 ^ s) ≤
      2 ^ (s - 2) * ∏ k ∈ Finset.Icc 1 s, Real.sin (Real.pi / 2 ^ k) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases h2 : s = 2
    · subst h2; exact base2
    by_cases h3 : s = 3
    · subst h3; exact base3
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    have ht : 2 ≤ t := by omega
    have ih' := ih t (by omega) ht
    have h1 := part1 t ht
    have hp : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have sp : ∀ d : ℝ, 1 < d → 0 ≤ Real.sin (Real.pi / d) := fun d hd =>
      Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity)
        (by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
    have hF : 0 ≤ 4 * Real.sin (Real.pi / (4 * 2 ^ t)) * Real.sin (Real.pi / (2 * 2 ^ t)) := by
      have a := sp (4 * 2 ^ t) (by linarith)
      have b := sp (2 * 2 ^ t) (by linarith)
      positivity
    have e2 : (2 : ℕ) ^ (t + 2) = 4 * 2 ^ t := by ring
    rw [e2]
    have hprod : ∏ k ∈ Finset.Icc 1 (t + 2), Real.sin (Real.pi / 2 ^ k) =
        (∏ k ∈ Finset.Icc 1 t, Real.sin (Real.pi / 2 ^ k)) *
          Real.sin (Real.pi / (2 * 2 ^ t)) * Real.sin (Real.pi / (4 * 2 ^ t)) := by
      rw [show t + 2 = (t + 1) + 1 by ring, Finset.prod_Icc_succ_top (by omega),
        Finset.prod_Icc_succ_top (by omega)]
      have a1 : Real.pi / 2 ^ (t + 1) = Real.pi / (2 * 2 ^ t) := by rw [pow_succ]; ring_nf
      have a2 : Real.pi / 2 ^ (t + 1 + 1) = Real.pi / (4 * 2 ^ t) := by
        rw [pow_succ, pow_succ]; ring_nf
      rw [a1, a2]
    have hpw : (2 : ℝ) ^ (t + 2 - 2) = 2 ^ (t - 2) * 4 := by
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
    calc OMA.S_arxiv_2108_13284.M (4 * 2 ^ t)
        ≤ OMA.S_arxiv_2108_13284.M (2 ^ t) *
            (4 * Real.sin (Real.pi / (4 * 2 ^ t)) * Real.sin (Real.pi / (2 * 2 ^ t))) := h1
      _ ≤ (2 ^ (t - 2) * ∏ k ∈ Finset.Icc 1 t, Real.sin (Real.pi / 2 ^ k)) *
            (4 * Real.sin (Real.pi / (4 * 2 ^ t)) * Real.sin (Real.pi / (2 * 2 ^ t))) :=
          mul_le_mul_of_nonneg_right ih' hF
      _ = 2 ^ (t + 2 - 2) * ∏ k ∈ Finset.Icc 1 (t + 2), Real.sin (Real.pi / 2 ^ k) := by
          rw [hprod, hpw]; ring

end ZetaAux2108

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13284.main :=
  ⟨fun s hs => ZetaAux2108.part1 s hs, fun s hs => ZetaAux2108.part2 s hs⟩
