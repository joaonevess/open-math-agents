import OMAStatements.S_mo_256996
import Mathlib

namespace ZetaAux

open OMA.S_mo_256996
open Finset

def P (e : Nat → Int) (d k : Nat) : Int := ∑ i ∈ range k, e i * e (i + d)

def fastTerm (e : Nat → Int) (N j : Nat) : Nat :=
  let d := j + 1
  let (_, lo, hi) := scan e d (N - d)
  (hi - lo).toNat

theorem scan_spec (e : Nat → Int) (d : Nat) : ∀ k, ∃ lo hi : Int,
    scan e d k = (P e d k, lo, hi) ∧
    (∃ a ≤ k, lo = P e d a) ∧ (∀ a ≤ k, lo ≤ P e d a) ∧
    (∃ b ≤ k, hi = P e d b) ∧ (∀ b ≤ k, P e d b ≤ hi) := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, 0, ?_, ⟨0, le_refl _, ?_⟩, ?_, ⟨0, le_refl _, ?_⟩, ?_⟩
    · simp [scan, P]
    · simp [P]
    · intro a ha
      obtain rfl : a = 0 := by omega
      simp [P]
    · simp [P]
    · intro a ha
      obtain rfl : a = 0 := by omega
      simp [P]
  | succ k ih =>
    obtain ⟨lo, hi, hs, ⟨a, ha, hloa⟩, hlo, ⟨b, hb, hhib⟩, hhi⟩ := ih
    have hP : P e d (k + 1) = P e d k + e k * e (k + d) := by
      simp [P, Finset.sum_range_succ]
    refine ⟨min lo (P e d (k + 1)), max hi (P e d (k + 1)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scan, hs]
      rw [hP]
    · by_cases h : lo ≤ P e d (k + 1)
      · exact ⟨a, by omega, by rw [min_eq_left h, hloa]⟩
      · exact ⟨k + 1, le_refl _, min_eq_right (le_of_not_ge h)⟩
    · intro a' ha'
      by_cases h : a' ≤ k
      · exact (min_le_left _ _).trans (hlo a' h)
      · obtain rfl : a' = k + 1 := by omega
        exact min_le_right _ _
    · by_cases h : P e d (k + 1) ≤ hi
      · exact ⟨b, by omega, by rw [max_eq_left h, hhib]⟩
      · exact ⟨k + 1, le_refl _, max_eq_right (le_of_not_ge h)⟩
    · intro b' hb'
      by_cases h : b' ≤ k
      · exact (hhi b' h).trans (le_max_left _ _)
      · obtain rfl : b' = k + 1 := by omega
        exact le_max_right _ _

theorem fast_term (e : Nat → Int) (N j : Nat) : ∃ lo hi : Int,
    (∃ a ≤ N - (j + 1), lo = P e (j + 1) a) ∧ (∀ a ≤ N - (j + 1), lo ≤ P e (j + 1) a) ∧
    (∃ b ≤ N - (j + 1), hi = P e (j + 1) b) ∧ (∀ b ≤ N - (j + 1), P e (j + 1) b ≤ hi) ∧
    fastTerm e N j = (hi - lo).toNat := by
  obtain ⟨lo, hi, hs, h1, h2, h3, h4⟩ := scan_spec e (j + 1) (N - (j + 1))
  exact ⟨lo, hi, h1, h2, h3, h4, by simp only [fastTerm, hs]⟩

theorem sum_eq (e : Nat → Int) (d1 m Δ : Nat) :
    ∑ i ∈ range m, e (i + d1) * e (i + (d1 + Δ)) = P e Δ (d1 + m) - P e Δ d1 := by
  unfold P
  rw [Finset.sum_range_add]
  rw [add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i + d1 = d1 + i := add_comm _ _
  have h2 : i + (d1 + Δ) = d1 + i + Δ := by ring
  rw [h1, h2]

theorem le_brute (N : Nat) (e : Nat → Int) (d1 d2 m : Nat) (h1 : d1 < d2) (h2 : d2 < N)
    (h3 : m < N - d2 + 1) :
    (∑ i ∈ range m, e (i + d1) * e (i + d2)).natAbs ≤ brute N e := by
  unfold brute
  have h3' := Finset.le_sup
    (f := fun m => (∑ i ∈ range m, e (i + d1) * e (i + d2)).natAbs) (mem_range.mpr h3)
  have h2' := Finset.le_sup
    (f := fun d1' => (range (N - d2 + 1)).sup
      (fun m => (∑ i ∈ range m, e (i + d1') * e (i + d2)).natAbs)) (mem_range.mpr h1)
  have h1' := Finset.le_sup
    (f := fun d2' => (range d2').sup (fun d1' => (range (N - d2' + 1)).sup
      (fun m => (∑ i ∈ range m, e (i + d1') * e (i + d2')).natAbs))) (mem_range.mpr h2)
  exact h3'.trans (h2'.trans h1')

theorem main_eq (N : Nat) (e : Nat → Int) : brute N e = fast N e := by
  have hfast : fast N e = (Finset.range N).sup (fastTerm e N) := rfl
  rw [hfast]
  apply le_antisymm
  · unfold brute
    refine Finset.sup_le fun d2 hd2 => Finset.sup_le fun d1 hd1 => Finset.sup_le fun m hm => ?_
    rw [mem_range] at hd2 hd1 hm
    obtain ⟨j, rfl⟩ : ∃ j, d2 = d1 + (j + 1) := ⟨d2 - d1 - 1, by omega⟩
    obtain ⟨lo, hi, -, hlo, -, hhi, hfe⟩ := fast_term e N j
    have h1 : d1 ≤ N - (j + 1) := by omega
    have h2 : d1 + m ≤ N - (j + 1) := by omega
    have hsum := sum_eq e d1 m (j + 1)
    refine le_trans ?_ (Finset.le_sup (f := fastTerm e N) (mem_range.mpr (by omega : j < N)))
    rw [hfe, hsum]
    have := hlo d1 h1
    have := hlo _ h2
    have := hhi d1 h1
    have := hhi _ h2
    omega
  · refine Finset.sup_le fun j hj => ?_
    rw [mem_range] at hj
    obtain ⟨lo, hi, ⟨a, ha, hloa⟩, hlo, ⟨b, hb, hhib⟩, hhi, hfe⟩ := fast_term e N j
    rw [hfe]
    have hba := hhi a ha
    subst hloa
    subst hhib
    rcases lt_trichotomy a b with hab | hab | hab
    · have := le_brute N e a (a + (j + 1)) (b - a) (by omega) (by omega) (by omega)
      rw [sum_eq e a (b - a) (j + 1), Nat.add_sub_of_le hab.le] at this
      refine le_trans ?_ this
      omega
    · subst hab
      simp
    · have := le_brute N e b (b + (j + 1)) (a - b) (by omega) (by omega) (by omega)
      rw [sum_eq e b (a - b) (j + 1), Nat.add_sub_of_le hab.le] at this
      refine le_trans ?_ this
      omega

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  exact ZetaAux.main_eq N e
