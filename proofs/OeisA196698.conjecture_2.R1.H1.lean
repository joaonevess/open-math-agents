import OMAReductions.R_OeisA196698_conjecture_2_R1
import Mathlib

namespace A5A196698

lemma pow_fact_modEq (N L t : ℕ) (hN : 0 < N) (hNL : N ≤ L) (hc : Nat.Coprime 3 N) :
    3 ^ (t * L.factorial) ≡ 1 [MOD N] := by
  have hφ : N.totient ∣ L.factorial :=
    Nat.dvd_factorial (Nat.totient_pos.mpr hN) ((Nat.totient_le N).trans hNL)
  obtain ⟨c, hc'⟩ := hφ
  have h1 : 3 ^ N.totient ≡ 1 [MOD N] := Nat.ModEq.pow_totient hc
  rw [hc', show t * (N.totient * c) = N.totient * (t * c) by ring, pow_mul]
  simpa using h1.pow (t * c)

lemma np (V N c d X Y : ℕ) (h2 : 2 ≤ N) (hlt : N < V) (hcd : c ≡ d [MOD N])
    (hXY : X ≡ Y [MOD N]) (hX : V + c = X) (hY : N + d = Y) : ¬ V.Prime := by
  intro hp
  have h1 : V + c ≡ N + d [MOD N] := by rw [hX, hY]; exact hXY
  have h2' : V ≡ N [MOD N] := Nat.ModEq.add_right_cancel hcd h1
  have h3 : V ≡ 0 [MOD N] := h2'.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  have hdvd : N ∣ V := (Nat.modEq_zero_iff_dvd).1 h3
  rcases hp.eq_one_or_self_of_dvd N hdvd with h | h <;> omega

lemma np3 (V : ℕ) (h : 3 ∣ V) (h' : 3 < V) : ¬ V.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega

lemma forms (A B P Q : ℕ) (hP9 : 9 ≤ P) (hP3 : 3 ∣ P) (hQ : Q = 1 ∨ 3 ∣ Q) (hQ1 : 1 ≤ Q)
    (hPQ : 3 * Q ≤ P) (hA3 : 3 * P ≤ A) (hA : 3 ∣ A) (hBQ : Q ≤ B) (hBA : B ≤ A)
    (hdiff : 3 * (P - Q) ≤ A - B) (hB1 : Q = 1 → B = 1)
    (hmod : ∀ N, 0 < N → N ≤ 2 * P + 2 → ¬ 3 ∣ N → A ≡ P [MOD N] ∧ B ≡ Q [MOD N]) :
    (¬ (A + B + 1).Prime ∧ ¬ (A + B - 1).Prime) ∧
      (¬ (A - B + 1).Prime ∧ ¬ (A - B - 1).Prime) := by
  rcases hQ with hQ | hQ3
  · subst hQ
    have hB := hB1 rfl
    subst hB
    obtain ⟨a1, b1⟩ := hmod (P + 1 + 1) (by omega) (by omega) (by omega)
    obtain ⟨a4, b4⟩ := hmod (P - 1 - 1) (by omega) (by omega) (by omega)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact np _ (P + 1 + 1) 0 0 (A + 1 + 1) (P + 1 + 1) (by omega) (by omega)
        (Nat.ModEq.refl 0) ((a1.add b1).add (Nat.ModEq.refl 1)) (by omega) (by omega)
    · rw [show A + 1 - 1 = A by omega]
      exact np3 A hA (by omega)
    · rw [show A - 1 + 1 = A by omega]
      exact np3 A hA (by omega)
    · exact np _ (P - 1 - 1) (1 + 1) (1 + 1) A P (by omega) (by omega)
        (Nat.ModEq.refl _) a4 (by omega) (by omega)
  · obtain ⟨a1, b1⟩ := hmod (P + Q + 1) (by omega) (by omega) (by omega)
    obtain ⟨a2, b2⟩ := hmod (P + Q - 1) (by omega) (by omega) (by omega)
    obtain ⟨a3, b3⟩ := hmod (P - Q + 1) (by omega) (by omega) (by omega)
    obtain ⟨a4, b4⟩ := hmod (P - Q - 1) (by omega) (by omega) (by omega)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact np _ (P + Q + 1) 0 0 (A + B + 1) (P + Q + 1) (by omega) (by omega)
        (Nat.ModEq.refl 0) ((a1.add b1).add (Nat.ModEq.refl 1)) (by omega) (by omega)
    · exact np _ (P + Q - 1) 1 1 (A + B) (P + Q) (by omega) (by omega)
        (Nat.ModEq.refl 1) (a2.add b2) (by omega) (by omega)
    · exact np _ (P - Q + 1) B Q (A + 1) (P + 1) (by omega) (by omega)
        b3 (a3.add (Nat.ModEq.refl 1)) (by omega) (by omega)
    · exact np _ (P - Q - 1) (B + 1) (Q + 1) A P (by omega) (by omega)
        (b4.add (Nat.ModEq.refl 1)) a4 (by omega) (by omega)

lemma pow3_le {a b : ℕ} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) h

end A5A196698

open A5A196698 in
theorem OMA.solution : OMA.R_OeisA196698_conjecture_2_R1.H1 := by
  intro m t hm ht n k hk hcase
  have hn : n = m + t * (2 * 3 ^ m + 2).factorial := rfl
  have hL : 1 ≤ (2 * 3 ^ m + 2).factorial := Nat.factorial_pos _
  have htL : 1 ≤ t * (2 * 3 ^ m + 2).factorial :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hP9 : 9 ≤ 3 ^ m := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ m := pow3_le hm
  have hP3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hU3 : 3 ≤ 3 ^ (t * (2 * 3 ^ m + 2).factorial) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ _ := pow3_le htL
  have hUmod : ∀ N, 0 < N → N ≤ 2 * 3 ^ m + 2 → ¬ 3 ∣ N →
      3 ^ (t * (2 * 3 ^ m + 2).factorial) ≡ 1 [MOD N] := by
    intro N hN hNle h3
    exact pow_fact_modEq N _ t hN hNle ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  have hA : 3 ^ n = 3 ^ m * 3 ^ (t * (2 * 3 ^ m + 2).factorial) := by
    rw [hn, pow_add]
  have hA3 : 3 * 3 ^ m ≤ 3 ^ n := by
    rw [hA, mul_comm 3]
    exact Nat.mul_le_mul_left _ hU3
  have hAd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have hAmod : ∀ N, 0 < N → N ≤ 2 * 3 ^ m + 2 → ¬ 3 ∣ N → 3 ^ n ≡ 3 ^ m [MOD N] := by
    intro N hN hNle h3
    rw [hA]
    simpa using (Nat.ModEq.refl (3 ^ m)).mul (hUmod N hN hNle h3)
  have hBA : 3 ^ k ≤ 3 ^ n := pow3_le hk.le
  rcases hcase with hlow | hhigh
  · have hPQ : 3 * 3 ^ k ≤ 3 ^ m := by
      calc 3 * 3 ^ k = 3 ^ (k + 1) := by ring
        _ ≤ 3 ^ m := pow3_le (by omega)
    apply forms (3 ^ n) (3 ^ k) (3 ^ m) (3 ^ k) hP9 hP3 ?_ (Nat.one_le_pow _ _ (by norm_num : 0 < 3)) hPQ hA3 hAd
      le_rfl hBA (by omega) id ?_
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · left
        simp [h0]
      · right
        exact dvd_pow_self 3 (by omega)
    · intro N hN hNle h3
      exact ⟨hAmod N hN hNle h3, Nat.ModEq.refl _⟩
  · obtain ⟨s, hs⟩ : ∃ s, k = s + t * (2 * 3 ^ m + 2).factorial := ⟨k + m - n, by omega⟩
    have hs1 : 1 ≤ s := by omega
    have hsm : s < m := by omega
    have hB : 3 ^ k = 3 ^ s * 3 ^ (t * (2 * 3 ^ m + 2).factorial) := by
      rw [hs, pow_add]
    have hQ3 : 3 ≤ 3 ^ s := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ _ := pow3_le hs1
    have hPQ : 3 * 3 ^ s ≤ 3 ^ m := by
      calc 3 * 3 ^ s = 3 ^ (s + 1) := by ring
        _ ≤ 3 ^ m := pow3_le (by omega)
    have hdiff : 3 * (3 ^ m - 3 ^ s) ≤ 3 ^ n - 3 ^ k := by
      rw [hA, hB, ← Nat.sub_mul, mul_comm 3]
      exact Nat.mul_le_mul_left _ hU3
    apply forms (3 ^ n) (3 ^ k) (3 ^ m) (3 ^ s) hP9 hP3 (Or.inr (dvd_pow_self 3 (by omega)))
      (by omega) hPQ hA3 hAd (pow3_le (by omega)) hBA hdiff (fun h => by omega) ?_
    intro N hN hNle h3
    refine ⟨hAmod N hN hNle h3, ?_⟩
    rw [hB]
    simpa using (Nat.ModEq.refl (3 ^ s)).mul (hUmod N hN hNle h3)
