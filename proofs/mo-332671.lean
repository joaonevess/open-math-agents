import OMAStatements.S_mo_332671

namespace ZetaAux
open OMA.S_mo_332671

def ex {n : ℕ} (v : Fin n → ℤ) (k : ℕ) : ℤ := if h : k < n then v ⟨k, h⟩ else 0

lemma ex_lt {n : ℕ} (v : Fin n → ℤ) (k : Fin n) : ex v k.val = v k := by
  simp [ex]

lemma ex_ge {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (h : n ≤ k) : ex v k = 0 := by
  simp [ex, not_lt.mpr h]

def gq (w X : ℕ → ℤ) (l k : ℕ) : ℤ :=
  w k * ((if k = l then X k else 0) + (if k + 1 = l then -1 else 0) +
    (if l + 1 = k then -1 else 0)) * w l

lemma quad_nat (n : ℕ) (w X : ℕ → ℤ) (hw : ∀ k, n ≤ k → w k = 0) :
    ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, gq w X l k
      = ∑ k ∈ Finset.range n, (X k - 2) * w k ^ 2 + w 0 ^ 2 +
        ∑ k ∈ Finset.range n, (w k - w (k + 1)) ^ 2 := by
  have S1 : ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n,
      w k * (if k = l then X k else 0) * w l = ∑ k ∈ Finset.range n, X k * w k ^ 2 := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl]; ring
    · intro k _ hk; rw [if_neg hk]; ring
    · intro h; exact absurd hl h
  have S2 : ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n,
      w k * (if k + 1 = l then (-1 : ℤ) else 0) * w l
        = -∑ k ∈ Finset.range n, w k * w (k + 1) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k + 1 < n
    · rw [Finset.sum_eq_single (k + 1)]
      · rw [if_pos rfl]; ring
      · intro l _ hl; rw [if_neg (Ne.symm hl)]; ring
      · intro h'; exact absurd (Finset.mem_range.mpr h) h'
    · have h0 : w (k + 1) = 0 := hw _ (by omega)
      rw [h0, mul_zero, neg_zero]
      apply Finset.sum_eq_zero
      intro l hl
      have hne : k + 1 ≠ l := by
        intro e
        have := Finset.mem_range.mp hl
        omega
      rw [if_neg hne]; ring
  have S3 : ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n,
      w k * (if l + 1 = k then (-1 : ℤ) else 0) * w l
        = -∑ k ∈ Finset.range n, w k * w (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : l + 1 < n
    · rw [Finset.sum_eq_single (l + 1)]
      · rw [if_pos rfl]; ring
      · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
      · intro h'; exact absurd (Finset.mem_range.mpr h) h'
    · have h0 : w (l + 1) = 0 := hw _ (by omega)
      rw [mul_comm (w l) (w (l + 1)), h0, zero_mul, neg_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hne : l + 1 ≠ k := by
        intro e
        have := Finset.mem_range.mp hk
        omega
      rw [if_neg hne]; ring
  have hsplit : ∀ l k, gq w X l k =
      w k * (if k = l then X k else 0) * w l +
      w k * (if k + 1 = l then (-1 : ℤ) else 0) * w l +
      w k * (if l + 1 = k then (-1 : ℤ) else 0) * w l := by
    intro l k; unfold gq; ring
  simp only [hsplit, Finset.sum_add_distrib, S1, S2, S3]
  have e1 : ∑ k ∈ Finset.range n, (w k - w (k + 1)) ^ 2 =
      ∑ k ∈ Finset.range n, w k ^ 2 - 2 * ∑ k ∈ Finset.range n, w k * w (k + 1) +
        ∑ k ∈ Finset.range n, w (k + 1) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have e2 : ∑ k ∈ Finset.range n, (X k - 2) * w k ^ 2 =
      ∑ k ∈ Finset.range n, X k * w k ^ 2 - 2 * ∑ k ∈ Finset.range n, w k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have e5 : w n = 0 := hw n le_rfl
  have e3 : ∑ k ∈ Finset.range (n + 1), w k ^ 2 = ∑ k ∈ Finset.range n, w k ^ 2 := by
    rw [Finset.sum_range_succ, e5]; ring
  have e4 : ∑ k ∈ Finset.range (n + 1), w k ^ 2 =
      ∑ k ∈ Finset.range n, w (k + 1) ^ 2 + w 0 ^ 2 :=
    Finset.sum_range_succ' (fun k => w k ^ 2) n
  rw [e1, e2]
  linarith

lemma form_split {n : ℕ} (x : Fin n → ℕ) (k l : Fin n) :
    form x k l = (if k.val = l.val then ex (fun i => (x i : ℤ)) k.val else 0) +
      (if k.val + 1 = l.val then -1 else 0) + (if l.val + 1 = k.val then -1 else 0) := by
  have hk : ex (fun i => (x i : ℤ)) k.val = (x k : ℤ) := ex_lt _ k
  rw [hk]
  unfold form
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

lemma quad_fin {n : ℕ} (x : Fin n → ℕ) (v : Fin n → ℤ) :
    ∑ l : Fin n, ∑ k : Fin n, v k * form x k l * v l =
      ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, gq (ex v) (ex (fun i => (x i : ℤ))) l k := by
  calc ∑ l : Fin n, ∑ k : Fin n, v k * form x k l * v l
      = ∑ l : Fin n, ∑ k : Fin n, gq (ex v) (ex (fun i => (x i : ℤ))) l.val k.val := by
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro k _
        rw [form_split]
        unfold gq
        simp only [ex_lt]
    _ = ∑ l : Fin n, ∑ k ∈ Finset.range n, gq (ex v) (ex (fun i => (x i : ℤ))) l.val k := by
        apply Finset.sum_congr rfl; intro l _
        exact Fin.sum_univ_eq_sum_range (fun k => gq (ex v) (ex (fun i => (x i : ℤ))) l.val k) n
    _ = ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range n, gq (ex v) (ex (fun i => (x i : ℤ))) l k :=
        Fin.sum_univ_eq_sum_range
          (fun l => ∑ k ∈ Finset.range n, gq (ex v) (ex (fun i => (x i : ℤ))) l k) n

lemma col_bound {n : ℕ} (x : Fin n → ℕ) (hx : ∀ j, 2 ≤ x j) (v : Fin n → ℤ) (c : ℤ)
    (hQ : ∑ l : Fin n, ∑ k : Fin n, v k * form x k l * v l = c) (i : Fin n) : |v i| ≤ c := by
  rw [quad_fin, quad_nat n _ _ (fun k hk => ex_ge v k hk)] at hQ
  set w := ex v with hwdef
  have hw : ∀ k, n ≤ k → w k = 0 := fun k hk => ex_ge v k hk
  have hX : ∀ k ∈ Finset.range n, 2 ≤ ex (fun i => (x i : ℤ)) k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have := ex_lt (fun i => (x i : ℤ)) ⟨k, hk'⟩
    simp only at this
    rw [this]
    exact_mod_cast hx ⟨k, hk'⟩
  have hA1 : 0 ≤ ∑ k ∈ Finset.range n, (ex (fun i => (x i : ℤ)) k - 2) * w k ^ 2 := by
    apply Finset.sum_nonneg
    intro k hk
    have := hX k hk
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hind : ∀ m : ℕ, |w m| ≤ |w 0| + ∑ k ∈ Finset.range m, |w k - w (k + 1)| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := abs_sub_abs_le_abs_sub (w (m + 1)) (w m)
      rw [abs_sub_comm] at this
      linarith
  have hsq : ∀ t : ℤ, |t| ≤ t ^ 2 := by
    intro t
    have := Int.le_self_sq |t|
    rwa [sq_abs] at this
  have hmono : ∑ k ∈ Finset.range i.val, |w k - w (k + 1)| ≤
      ∑ k ∈ Finset.range n, |w k - w (k + 1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt.le)
      (fun _ _ _ => abs_nonneg _)
  have hsum : ∑ k ∈ Finset.range n, |w k - w (k + 1)| ≤
      ∑ k ∈ Finset.range n, (w k - w (k + 1)) ^ 2 :=
    Finset.sum_le_sum (fun k _ => hsq _)
  have hi := hind i.val
  have hvi : w i.val = v i := ex_lt v i
  rw [hvi] at hi
  have h0 := hsq (w 0)
  linarith

lemma mem_cand {n : ℕ} (x : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, |A i j| ≤ x j) : A ∈ candidates x := by
  unfold candidates
  rw [Finset.mem_image]
  refine ⟨fun i j => ⟨(A i j + x j).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
  · have := abs_le.mp (h i j)
    omega
  · ext i j
    have := abs_le.mp (h i j)
    simp only [Matrix.of_apply]
    omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_332671.main := by
  intro n x hx _ A
  unfold OMA.S_mo_332671.solutions
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨ZetaAux.mem_cand x A ?_, h⟩
    intro i j
    have h1 : (A.transpose * OMA.S_mo_332671.form x * A) j j = OMA.S_mo_332671.form x j j := by
      rw [h]
    have h2 : OMA.S_mo_332671.form x j j = (x j : ℤ) := by
      simp [OMA.S_mo_332671.form]
    have hQ : ∑ l : Fin n, ∑ k : Fin n, A k j * OMA.S_mo_332671.form x k l * A l j = (x j : ℤ) := by
      rw [← h2, ← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact ZetaAux.col_bound x hx (fun k => A k j) (x j) hQ i
