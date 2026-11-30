import OMAReductions.R_oeis_a269513_R1

namespace A8A269513

open OMA.S_oeis_a269513

lemma class_infinite (n : ℕ) : ∃ p, n < p ∧ InClass p := by
  have hu : IsUnit (5 : ZMod 8) := by decide
  obtain ⟨p, hpn, hp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu n
  refine ⟨p, hpn, hp, ?_⟩
  have := congrArg ZMod.val hpq
  rw [ZMod.val_natCast] at this
  exact this

lemma big_gap (B : ℕ) : ∃ u v, Adjacent u v ∧ B < v - u := by
  classical
  set M := (B + 5).factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos _
  have hM5 : B + 5 ≤ M := Nat.self_le_factorial _
  have hex : ∃ v, M + 1 < v ∧ InClass v := class_infinite (M + 1)
  have hv : M + 1 < Nat.find hex ∧ InClass (Nat.find hex) := Nat.find_spec hex
  have hvmin : ∀ w, M + 1 < w → w < Nat.find hex → ¬ InClass w :=
    fun w h1 h2 h3 ↦ Nat.find_min hex h2 ⟨h1, h3⟩
  have hcomp : ∀ j, 2 ≤ j → j ≤ B + 5 → ¬ (M + j).Prime := by
    intro j hj1 hj2 hp
    have hd : j ∣ M + j := Nat.dvd_add (Nat.dvd_factorial (by omega) hj2) dvd_rfl
    rcases hp.eq_one_or_self_of_dvd j hd with h | h <;> omega
  have hvB : M + B + 5 < Nat.find hex := by
    by_contra h
    push Not at h
    have hc := hcomp (Nat.find hex - M) (by omega) (by omega)
    rw [show M + (Nat.find hex - M) = Nat.find hex by omega] at hc
    exact hc hv.2.1
  have h5 : InClass 5 := ⟨by norm_num, by norm_num⟩
  have hu : InClass (Nat.findGreatest InClass (M + 1)) :=
    Nat.findGreatest_spec (by omega) h5
  have hule : Nat.findGreatest InClass (M + 1) ≤ M + 1 := Nat.findGreatest_le _
  refine ⟨Nat.findGreatest InClass (M + 1), Nat.find hex, ⟨hu, hv.2, by omega, ?_⟩, by omega⟩
  intro r hr1 hr2 hr
  rcases le_or_gt r (M + 1) with h | h
  · exact Nat.findGreatest_is_greatest hr1 h hr
  · exact hvmin r h hr2 hr

theorem h1 : {q : ℕ | RecordEnding q}.Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨u0, v0, hadj0, hgap0⟩ := big_gap N
  have hex : ∃ q, ∃ p, Adjacent p q ∧ N < q - p := ⟨v0, u0, hadj0, hgap0⟩
  obtain ⟨p, hpq, hgap⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨p, hpq, ?_⟩, by omega⟩
  intro u v hv huv
  have hn : ¬ ∃ p, Adjacent p v ∧ N < v - p := Nat.find_min hex hv
  push Not at hn
  have := hn u huv
  omega

end A8A269513

theorem OMA.solution : OMA.R_oeis_a269513_R1.H1 := A8A269513.h1
