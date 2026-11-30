import OMAReductions.R_oeis_a306382_R1

open OMA.S_oeis_a306382

namespace A7A306382

def isPen (m : ℕ) : Bool := (List.range 51).any fun y => Pen y == m

theorem isPen_pen (y : ℕ) (hy : y < 51) : isPen (Pen y) = true := by
  unfold isPen
  rw [List.any_eq_true]
  exact ⟨y, List.mem_range.2 hy, by simp⟩

def bad (n : ℕ) : Bool :=
  (List.range 51).all fun x => (List.range 51).all fun z =>
    decide (n < Pen x + 2 * Pen z) || !isPen (n - Pen x - 2 * Pen z)

theorem bad_sound (n : ℕ) (h : bad n = true) :
    ∀ x y z : ℕ, x < 51 → y < 51 → z < 51 → n ≠ Pen x + Pen y + 2 * Pen z := by
  intro x y z hx hy hz heq
  have h1 := List.all_eq_true.1 h x (List.mem_range.2 hx)
  have h2 := List.all_eq_true.1 h1 z (List.mem_range.2 hz)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
  rcases h2 with h2 | h2
  · omega
  · have e : n - Pen x - 2 * Pen z = Pen y := by omega
    rw [e, isPen_pen y hy] at h2
    exact absurd h2 (by decide)

theorem b9 : bad 9 = true := by decide +kernel

theorem b18 : bad 18 = true := by decide +kernel

theorem b21 : bad 21 = true := by decide +kernel

theorem b28 : bad 28 = true := by decide +kernel

theorem b31 : bad 31 = true := by decide +kernel

theorem b39 : bad 39 = true := by decide +kernel

theorem b43 : bad 43 = true := by decide +kernel

theorem b55 : bad 55 = true := by decide +kernel

theorem b69 : bad 69 = true := by decide +kernel

theorem b74 : bad 74 = true := by decide +kernel

theorem b89 : bad 89 = true := by decide +kernel

theorem b90 : bad 90 = true := by decide +kernel

theorem b98 : bad 98 = true := by decide +kernel

theorem b109 : bad 109 = true := by decide +kernel

theorem b111 : bad 111 = true := by decide +kernel

theorem b113 : bad 113 = true := by decide +kernel

theorem b134 : bad 134 = true := by decide +kernel

theorem b135 : bad 135 = true := by decide +kernel

theorem b144 : bad 144 = true := by decide +kernel

theorem b193 : bad 193 = true := by decide +kernel

theorem b202 : bad 202 = true := by decide +kernel

theorem b214 : bad 214 = true := by decide +kernel

theorem b230 : bad 230 = true := by decide +kernel

theorem b243 : bad 243 = true := by decide +kernel

theorem b260 : bad 260 = true := by decide +kernel

theorem b265 : bad 265 = true := by decide +kernel

theorem b273 : bad 273 = true := by decide +kernel

theorem b275 : bad 275 = true := by decide +kernel

theorem b310 : bad 310 = true := by decide +kernel

theorem b510 : bad 510 = true := by decide +kernel

theorem b553 : bad 553 = true := by decide +kernel

theorem b698 : bad 698 = true := by decide +kernel

theorem b699 : bad 699 = true := by decide +kernel

theorem b749 : bad 749 = true := by decide +kernel

theorem b773 : bad 773 = true := by decide +kernel

theorem b780 : bad 780 = true := by decide +kernel

theorem b865 : bad 865 = true := by decide +kernel

theorem b878 : bad 878 = true := by decide +kernel

theorem b945 : bad 945 = true := by decide +kernel

theorem b965 : bad 965 = true := by decide +kernel

theorem b1219 : bad 1219 = true := by decide +kernel

theorem b1398 : bad 1398 = true := by decide +kernel

theorem b1413 : bad 1413 = true := by decide +kernel

theorem b2153 : bad 2153 = true := by decide +kernel

theorem b2168 : bad 2168 = true := by decide +kernel

theorem b2335 : bad 2335 = true := by decide +kernel

theorem b2828 : bad 2828 = true := by decide +kernel

theorem b3178 : bad 3178 = true := by decide +kernel

theorem b3793 : bad 3793 = true := by decide +kernel

theorem all_bad : ([9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793] : List ℕ).all bad = true := by
  simp only [List.all_cons, List.all_nil, b9, b18, b21, b28, b31, b39, b43, b55, b69, b74, b89, b90, b98, b109, b111, b113, b134, b135, b144, b193, b202, b214, b230, b243, b260, b265, b273, b275, b310, b510, b553, b698, b699, b749, b773, b780, b865, b878, b945, b965, b1219, b1398, b1413, b2153, b2168, b2335, b2828, b3178, b3793, Bool.and_true]

end A7A306382

theorem OMA.solution : OMA.R_oeis_a306382_R1.H1 := by
  intro n hn
  exact A7A306382.bad_sound n (List.all_eq_true.1 A7A306382.all_bad n hn)
