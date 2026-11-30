import OMAReductions.R_oeis_a038664_R1

namespace A9F038664

def isPr (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 640000) &&
    (List.range' 2 799).all (fun d => decide (p < d * d) || p % d != 0)

lemma isPr_sound (p : ℕ) (h : isPr p = true) : p.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hb⟩, hall⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hd := Nat.minFac_dvd p
  have hm2 := hmp.two_le
  have hle : p.minFac ≤ 800 := by nlinarith
  rcases hall p.minFac ⟨by omega, by omega⟩ with h | h
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd hd)

def compB (q : ℕ) : Bool :=
  (List.range' 2 799).any (fun d => q % d == 0 && decide (d < q))

lemma compB_sound (q : ℕ) (h : compB q = true) : ¬ q.Prime := by
  simp only [compB, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨d, ⟨hd2, -⟩, hdq, hlt⟩ := h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdq) hd2 hlt

def ok (e : ℕ × ℕ) : Bool :=
  isPr e.2 && isPr (e.2 + 2 * e.1) && (List.range' (e.2 + 1) (2 * e.1 - 1)).all compB

lemma sound (e : ℕ × ℕ) (h1 : 1 ≤ e.1) (h : ok e = true) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * e.1) ∧
      ∀ q : ℕ, p < q → q < p + 2 * e.1 → ¬Nat.Prime q := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at h
  obtain ⟨⟨hp, hp2⟩, hall⟩ := h
  refine ⟨e.2, isPr_sound _ hp, isPr_sound _ hp2, fun q hq1 hq2 => compB_sound q (hall q ⟨by omega, by omega⟩)⟩

def tbl : List (ℕ × ℕ) := [(1, 3), (2, 7), (3, 23), (4, 89), (5, 139), (6, 199), (7, 113), (8, 1831),
  (9, 523), (10, 887), (11, 1129), (12, 1669), (13, 2477), (14, 2971), (15, 4297), (16, 5591),
  (17, 1327), (18, 9551), (19, 30593), (20, 19333), (21, 16141), (22, 15683), (23, 81463),
  (24, 28229), (25, 31907), (26, 19609), (27, 35617), (28, 82073), (29, 44293), (30, 43331),
  (31, 34061), (32, 89689), (33, 162143), (34, 134513), (35, 173359), (36, 31397), (37, 404597),
  (38, 212701), (39, 188029), (40, 542603)]

theorem tbl_cov : tbl.map Prod.fst = List.range' 1 40 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tbl_ok : tbl.all ok = true := by decide +kernel

end A9F038664

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n hn1 hn2
  have hmem : n ∈ A9F038664.tbl.map Prod.fst := by
    rw [A9F038664.tbl_cov, List.mem_range'_1]
    omega
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact A9F038664.sound e hn1 (List.all_eq_true.mp A9F038664.tbl_ok e he)
