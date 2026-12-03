import OMAStatements.S_mo_159370

namespace ZetaAux
open OMA.S_mo_159370 Filter Asymptotics

def fa (n : ℕ) : ℕ := if n % 2 = 0 then n else n * n
def fb (n : ℕ) : ℕ := if n % 2 = 0 then n * n else n

lemma fa_tendsto : Tendsto fa atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; unfold fa; split_ifs <;> nlinarith) tendsto_id

lemma fb_tendsto : Tendsto fb atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; unfold fb; split_ifs <;> nlinarith) tendsto_id

lemma not_leO_ab : ¬ leO ⟨fa, fa_tendsto⟩ ⟨fb, fb_tendsto⟩ := by
  intro h
  unfold leO at h
  rw [isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have hn := hN (2 * (N + ⌈c⌉₊) + 1) (by omega)
  have h1 : (2 * (N + ⌈c⌉₊) + 1) % 2 = 1 := by omega
  simp only [fa, fb, h1] at hn
  simp at hn
  have hc' : c < ((2 * (N + ⌈c⌉₊) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil c
    push_cast
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hpos : (0 : ℝ) < ((2 * (N + ⌈c⌉₊) + 1 : ℕ) : ℝ) := by positivity
  push_cast at hn hc' hpos
  rw [abs_of_pos hpos] at hn
  nlinarith

lemma not_leO_ba : ¬ leO ⟨fb, fb_tendsto⟩ ⟨fa, fa_tendsto⟩ := by
  intro h
  unfold leO at h
  rw [isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have hn := hN (2 * (N + ⌈c⌉₊ + 1)) (by omega)
  have h1 : (2 * (N + ⌈c⌉₊ + 1)) % 2 = 0 := by omega
  simp only [fa, fb, h1] at hn
  simp at hn
  have hc' : c < ((2 * (N + ⌈c⌉₊ + 1) : ℕ) : ℝ) := by
    have := Nat.le_ceil c
    push_cast
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hpos : (0 : ℝ) < ((2 * (N + ⌈c⌉₊ + 1) : ℕ) : ℝ) := by positivity
  push_cast at hn hc' hpos
  have hy : (0 : ℝ) < (N : ℝ) + ⌈c⌉₊ + 1 := by positivity
  rw [abs_of_pos hy] at hn
  nlinarith

end ZetaAux

open ZetaAux OMA.S_mo_159370 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, _, _, φ, _, hφ⟩
  rcases le_total (φ ⟨fa, fa_tendsto⟩) (φ ⟨fb, fb_tendsto⟩) with h | h
  · exact not_leO_ab ((hφ _ _).2 h)
  · exact not_leO_ba ((hφ _ _).2 h)
