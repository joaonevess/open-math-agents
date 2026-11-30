import OMAReductions.R_oeis_a361534_R1
import Mathlib

open OMA.S_oeis_a361534

namespace A7A361534

theorem count_pos_iff (x y z p : ℕ) :
    0 < divisibilityCount x y z p ↔ (p ∣ x ∨ p ∣ y ∨ p ∣ z) := by
  unfold divisibilityCount
  split_ifs <;> simp_all

theorem exists_chosen (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h2 : 2 ≤ x * y * z) : ∃ p, IsChosenPrime x y z p := by
  classical
  have hN0 : x * y * z ≠ 0 := by positivity
  have hmemS : ∀ q, q.Prime → 0 < divisibilityCount x y z q → q ∈ (x * y * z).primeFactors := by
    intro q hq hc
    rw [Nat.mem_primeFactors]
    refine ⟨hq, ?_, hN0⟩
    rcases (count_pos_iff x y z q).1 hc with h | h | h
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h y) z
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h x) z
    · exact Dvd.dvd.mul_left h (x * y)
  have hpos : ∀ q ∈ (x * y * z).primeFactors, 0 < divisibilityCount x y z q := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, _⟩ := hq
    rw [count_pos_iff]
    rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
    · rcases (Nat.Prime.dvd_mul hqp).1 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)
  have hSne : (x * y * z).primeFactors.Nonempty := by
    refine ⟨(x * y * z).minFac, ?_⟩
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, hN0⟩
  obtain ⟨p₀, hp₀S, hp₀min⟩ :=
    (x * y * z).primeFactors.exists_min_image (divisibilityCount x y z) hSne
  have hTne : ((x * y * z).primeFactors.filter
      (fun q => divisibilityCount x y z q = divisibilityCount x y z p₀)).Nonempty :=
    ⟨p₀, Finset.mem_filter.2 ⟨hp₀S, rfl⟩⟩
  have hmax := Finset.max'_mem _ hTne
  refine ⟨Finset.max' _ hTne, ?_⟩
  unfold IsChosenPrime
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hmax).1).1
  · exact hpos _ (Finset.mem_filter.1 hmax).1
  · intro q hq hqc
    have hqS := hmemS q hq hqc
    rw [(Finset.mem_filter.1 hmax).2]
    rcases lt_or_eq_of_le (hp₀min q hqS) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Finset.le_max' _ q (Finset.mem_filter.2 ⟨hqS, h.symm⟩)⟩

noncomputable def chosen (x y z : ℕ) : ℕ := Classical.epsilon (IsChosenPrime x y z)

theorem chosen_spec (x y z : ℕ) (h : ∃ p, IsChosenPrime x y z p) :
    IsChosenPrime x y z (chosen x y z) :=
  Classical.epsilon_spec h

noncomputable def nextVal (L : List ℕ) : ℕ :=
  sInf {v : ℕ | 0 < v ∧ chosen (L.getD (L.length - 3) 0) (L.getD (L.length - 2) 0)
    (L.getD (L.length - 1) 0) ∣ v ∧ v ∉ L}

noncomputable def gen : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 => gen n ++ [nextVal (gen n)]

noncomputable def seq (j : ℕ) : ℕ := (gen j).getD j 0

theorem gen_length (n : ℕ) : (gen n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gen, ih]

theorem gen_getD_succ (n j : ℕ) (hj : j < n + 3) :
    (gen (n + 1)).getD j 0 = (gen n).getD j 0 := by
  show (gen n ++ [nextVal (gen n)]).getD j 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [gen_length]; exact hj),
    ← List.getD_eq_getElem?_getD]

theorem gen_getD_le (n m j : ℕ) (hnm : n ≤ m) (hj : j < n + 3) :
    (gen m).getD j 0 = (gen n).getD j 0 := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => rw [gen_getD_succ m j (by omega), ih]

theorem gen_getD (n j : ℕ) (hj : j < n + 3) : (gen n).getD j 0 = seq j := by
  unfold seq
  rcases le_total j n with h | h
  · exact gen_getD_le j n j h (by omega)
  · exact (gen_getD_le n j j h hj).symm

theorem gen_eq (n : ℕ) : gen n = (List.range (n + 3)).map seq := by
  apply List.ext_getElem
  · simp [gen_length]
  · intro j h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hj : j < n + 3 := by rw [gen_length] at h1; exact h1
    rw [← gen_getD n j hj, List.getD_eq_getElem _ _ h1]

theorem seq_succ3 (n : ℕ) : seq (n + 3) = nextVal (gen n) := by
  rw [← gen_getD (n + 1) (n + 3) (by omega)]
  show (gen n ++ [nextVal (gen n)]).getD (n + 3) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [gen_length])]
  simp [gen_length]

theorem last3 (n : ℕ) : nextVal (gen n) = sInf {v : ℕ | 0 < v ∧
    chosen (seq n) (seq (n + 1)) (seq (n + 2)) ∣ v ∧ v ∉ gen n} := by
  unfold nextVal
  have e1 : (gen n).length - 3 = n := by rw [gen_length]; omega
  have e2 : (gen n).length - 2 = n + 1 := by rw [gen_length]; omega
  have e3 : (gen n).length - 1 = n + 2 := by rw [gen_length]; omega
  rw [e1, e2, e3, gen_getD n n (by omega), gen_getD n (n + 1) (by omega),
    gen_getD n (n + 2) (by omega)]

theorem sInf_spec (L : List ℕ) (p : ℕ) (hp : p.Prime) :
    (0 < sInf {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L} ∧ p ∣ sInf {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L} ∧
      sInf {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L} ∉ L) := by
  have hne : Set.Nonempty {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L} := by
    refine ⟨p * (L.sum + 1), by have := hp.pos; positivity, dvd_mul_right _ _, ?_⟩
    intro hmem
    have h1 := List.single_le_sum (fun y _ => Nat.zero_le y) _ hmem
    have h2 := hp.two_le
    have h3 : 1 * (L.sum + 1) ≤ p * (L.sum + 1) := Nat.mul_le_mul (by omega) (le_refl _)
    generalize p * (L.sum + 1) = w at h1 h3
    omega
  exact Nat.sInf_mem hne

theorem mem_gen (n v : ℕ) : v ∈ gen n ↔ ∃ j < n + 3, seq j = v := by
  rw [gen_eq n, List.mem_map]
  simp only [List.mem_range]

theorem seq_zero : seq 0 = 1 := by
  rw [← gen_getD 0 0 (by norm_num)]; rfl

theorem seq_one : seq 1 = 2 := by
  rw [← gen_getD 0 1 (by norm_num)]; rfl

theorem seq_two : seq 2 = 3 := by
  rw [← gen_getD 0 2 (by norm_num)]; rfl

theorem prod_ge (x y z : ℕ) (hx : 0 < x) (hy : 2 ≤ y) (hz : 0 < z) : 2 ≤ x * y * z := by
  have hxz : 1 ≤ x * z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem seq_pos : ∀ j, 0 < seq j ∧ (1 ≤ j → 2 ≤ seq j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => rw [seq_zero]; omega
    | 1, _ => rw [seq_one]; omega
    | 2, _ => rw [seq_two]; omega
    | n + 3, ih =>
      have hx := (ih n (by omega)).1
      have hy := (ih (n + 1) (by omega)).2 (by omega)
      have hz := (ih (n + 2) (by omega)).1
      have hc := chosen_spec _ _ _ (exists_chosen _ _ _ hx (by omega) hz (prod_ge _ _ _ hx hy hz))
      rw [seq_succ3, last3]
      obtain ⟨h0, hd, _⟩ := sInf_spec (gen n) _ hc.1
      have h3 := Nat.le_of_dvd h0 hd
      have h4 := hc.1.two_le
      omega

end A7A361534

open A7A361534 in
theorem OMA.solution : OMA.R_oeis_a361534_R1.H1 := by
  refine ⟨seq, seq_zero, seq_one, seq_two, ?_⟩
  intro n
  have hx := (seq_pos n).1
  have hy := (seq_pos (n + 1)).2 (by omega)
  have hz := (seq_pos (n + 2)).1
  have hc := chosen_spec _ _ _ (exists_chosen _ _ _ hx (by omega) hz (prod_ge _ _ _ hx hy hz))
  refine ⟨chosen (seq n) (seq (n + 1)) (seq (n + 2)), hc, ?_, ?_⟩
  · rw [Set.mem_setOf_eq, seq_succ3, last3]
    obtain ⟨h0, hd, hnot⟩ := sInf_spec (gen n) _ hc.1
    refine ⟨h0, hd, ?_⟩
    intro j hj heq
    exact hnot ((mem_gen n _).2 ⟨j, hj, heq⟩)
  · rintro v ⟨hv0, hvd, hvj⟩
    rw [seq_succ3, last3]
    apply Nat.sInf_le
    refine ⟨hv0, hvd, fun hmem => ?_⟩
    obtain ⟨j, hj, heq⟩ := (mem_gen n v).1 hmem
    exact hvj j hj heq
