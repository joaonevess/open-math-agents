import OMAReductions.R_oeis_a070931_R1
import Mathlib

namespace A5A070931

open OMA.S_oeis_a070931

lemma minCube_eq (k c : ℕ) (h1 : k ^ 2 ≤ c ^ 3) (h2 : (c - 1) ^ 3 < k ^ 2) (hc : 1 ≤ c) :
    minCube k = c ^ 3 - k ^ 2 := by
  have hmem : c ^ 3 - k ^ 2 ∈ {v : ℕ | ∃ x : ℤ, x ^ 3 - (k : ℤ) ^ 2 = v} := by
    refine ⟨c, ?_⟩
    push_cast [Nat.cast_sub h1]
    ring
  unfold minCube
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro v ⟨x, hx⟩
  have h2' : ((c : ℤ) - 1) ^ 3 < (k : ℤ) ^ 2 := by
    have : (((c - 1 : ℕ) : ℤ)) ^ 3 < (k : ℤ) ^ 2 := by exact_mod_cast h2
    rwa [Nat.cast_sub hc, Nat.cast_one] at this
  have hodd : StrictMono (fun a : ℤ => a ^ 3) := Odd.strictMono_pow (by decide)
  have hxc : (c : ℤ) ≤ x := by
    by_contra hlt
    push_neg at hlt
    have hle : x ≤ (c : ℤ) - 1 := by omega
    have := hodd.monotone hle
    have hv : (0 : ℤ) ≤ v := Int.natCast_nonneg v
    linarith
  have hx3 : (c : ℤ) ^ 3 ≤ x ^ 3 := hodd.monotone hxc
  have : ((c ^ 3 - k ^ 2 : ℕ) : ℤ) ≤ (v : ℤ) := by
    push_cast [Nat.cast_sub h1]
    linarith
  exact_mod_cast this

lemma minSquare_eq (k d : ℕ) (h1 : k ^ 3 ≤ d ^ 2) (h2 : (d - 1) ^ 2 < k ^ 3) (hd : 1 ≤ d) :
    minSquare k = d ^ 2 - k ^ 3 := by
  have hmem : d ^ 2 - k ^ 3 ∈ {v : ℕ | ∃ x : ℤ, x ^ 2 - (k : ℤ) ^ 3 = v} := by
    refine ⟨d, ?_⟩
    push_cast [Nat.cast_sub h1]
    ring
  unfold minSquare
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro v ⟨x, hx⟩
  have h2' : ((d : ℤ) - 1) ^ 2 < (k : ℤ) ^ 3 := by
    have : (((d - 1 : ℕ) : ℤ)) ^ 2 < (k : ℤ) ^ 3 := by exact_mod_cast h2
    rwa [Nat.cast_sub hd, Nat.cast_one] at this
  have hxd : (d : ℤ) ≤ |x| := by
    by_contra hlt
    push_neg at hlt
    have hle : |x| ≤ (d : ℤ) - 1 := by omega
    have h0 : 0 ≤ |x| := abs_nonneg x
    have := pow_le_pow_left₀ h0 hle 2
    rw [sq_abs] at this
    have hv : (0 : ℤ) ≤ v := Int.natCast_nonneg v
    linarith
  have hx2 : (d : ℤ) ^ 2 ≤ x ^ 2 := by
    have := pow_le_pow_left₀ (Int.natCast_nonneg d) hxd 2
    rwa [sq_abs] at this
  have : ((d ^ 2 - k ^ 3 : ℕ) : ℤ) ≤ (v : ℤ) := by
    push_cast [Nat.cast_sub h1]
    linarith
  exact_mod_cast this

def C : List ℕ := [0, 1, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25]

def D : List ℕ := [0, 1, 3, 6, 8, 12, 15, 19, 23, 27, 32, 37, 42, 47, 53, 59, 64, 71, 77, 83, 90, 97, 104, 111, 118, 125, 133, 141, 149, 157, 165, 173, 182, 190, 199, 208, 216, 226, 235, 244, 253, 263, 273, 282, 292, 302, 312, 323, 333, 343, 354, 365, 375, 386, 397, 408, 420, 431, 442, 454, 465, 477, 489, 501, 512, 525, 537, 549, 561, 574, 586, 599, 611, 624, 637, 650, 663, 676, 689, 703, 716, 729, 743, 757, 770, 784, 798, 812, 826, 840, 854, 869, 883, 897, 912, 926, 941, 956, 971, 986, 1000, 1016, 1031, 1046, 1061, 1076, 1092, 1107, 1123, 1138, 1154, 1170, 1186, 1202, 1218, 1234, 1250, 1266, 1282, 1299, 1315]

lemma table : ∀ k < 121, 1 ≤ k → k ^ 2 ≤ (C.getD k 0) ^ 3 ∧ (C.getD k 0 - 1) ^ 3 < k ^ 2 ∧
    1 ≤ C.getD k 0 ∧ k ^ 3 ≤ (D.getD k 0) ^ 2 ∧ (D.getD k 0 - 1) ^ 2 < k ^ 3 ∧
    1 ≤ D.getD k 0 ∧
    ((C.getD k 0) ^ 3 - k ^ 2 = (D.getD k 0) ^ 2 - k ^ 3 ↔
      (k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120)) := by
  decide +kernel

end A5A070931

theorem OMA.solution : OMA.R_oeis_a070931_R1.H3 := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [OMA.S_oeis_a070931.P]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := A5A070931.table k hk hk0
    unfold OMA.S_oeis_a070931.P
    rw [A5A070931.minCube_eq k _ h1 h2 h3, A5A070931.minSquare_eq k _ h4 h5 h6]
    rw [← h7]
    exact ⟨fun h => h.2, fun h => ⟨hk0, h⟩⟩
