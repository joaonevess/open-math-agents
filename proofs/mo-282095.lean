import OMAStatements.S_mo_282095

namespace ZKayles
open OMA.S_mo_282095

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mex_ne_zero_iff (values : Finset ℕ) : mex values ≠ 0 ↔ 0 ∈ values := by
  unfold mex
  rw [Ne, Nat.find_eq_zero]
  simp

theorem card_after (R : Finset V) (v : V) (hv : v ∈ R) : (afterMove G R v).card < R.card :=
  lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem hv)

theorem winning_iff (n : ℕ) : ∀ R : Finset V, R.card = n → (Winning G R ↔ nimber G R ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hR
    rw [Winning, nimber, mex_ne_zero_iff]
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    have key : ∀ v ∈ R, (Winning G (afterMove G R v) ↔ nimber G (afterMove G R v) ≠ 0) := fun v hv =>
      ih _ (hR ▸ card_after G R v hv) _ rfl
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by_contra fun h0 => h ((key v hv).2 h0)⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, fun hw => ((key v hv).1 hw) h⟩

theorem avail_insert [Fintype V] (chosen : Finset V) (v : V) (hv : v ∈ available G chosen) :
    available G (insert v chosen) = afterMove G (available G chosen) v := by
  ext w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_insert]
  simp only [available, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  constructor
  · rintro ⟨h1, h2⟩
    rw [not_or] at h1
    refine ⟨⟨h1.1, h1.2, fun u hu => h2 u (Or.inr hu)⟩, h2 v (Or.inl rfl)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨?_, ?_⟩
    · rw [not_or]
      exact ⟨h1, h2⟩
    · rintro u (rfl | hu)
      · exact h4
      · exact h3 u hu

end ZKayles

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨fun chosen v hv => ZKayles.avail_insert G chosen v hv, fun chosen => ?_⟩
  exact ZKayles.winning_iff G _ _ rfl
