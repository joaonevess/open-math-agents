import OMAStatements.S_mo_360747

namespace ZetaAux360747

open OMA.S_mo_360747

lemma ypin {be bf : Bool} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ bit be) (h2 : y ≤ bit bf)
    (h3 : bit be + bit bf - 1 ≤ y) : y = bit be * bit bf := by
  cases be <;> cases bf <;> norm_num [bit] at h1 h2 h3 ⊢ <;> linarith

lemma cons_ok (be bf : Bool) :
    0 ≤ bit be * bit bf ∧ bit be * bit bf ≤ bit be ∧ bit be * bit bf ≤ bit bf ∧
      bit be + bit bf - 1 ≤ bit be * bit bf := by
  cases be <;> cases bf <;> norm_num [bit]

lemma sums {L R : Type*} [DecidableEq L] [DecidableEq R] (E : Finset (L × R))
    (w : L × R → ℝ) (p : L × R → L × R → ℝ) (b : L × R → Bool) :
    (∑ e ∈ E, w e * bit (b e)) + ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * (bit (b e) * bit (b f)) =
    (∑ e ∈ E.filter fun e => b e = true, w e) +
      ∑ e ∈ E.filter fun e => b e = true,
        ∑ f ∈ (E.filter fun e => b e = true).erase e, p e f := by
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    cases h : b e <;> simp [bit, h]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    cases h : b e
    · simp [bit, h]
    · simp only [if_true]
      rw [← Finset.filter_erase, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      cases h' : b f <;> simp [bit, h']

lemma match_iff {L R : Type*} [DecidableEq L] [DecidableEq R] (E : Finset (L × R))
    (b : L × R → Bool) :
    (∀ e ∈ E.filter (fun e => b e = true), ∀ f ∈ E.filter (fun e => b e = true),
        e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) ↔
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → bit (b e) + bit (b f) ≤ 1) := by
  constructor
  · intro H e he f hf hne hshare
    by_contra hlt
    have hbe : b e = true ∧ b f = true := by
      cases h : b e <;> cases h' : b f <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; norm_num [bit, h, h'] at hlt)
    obtain ⟨hbe, hbf⟩ := hbe
    have := H e (Finset.mem_filter.2 ⟨he, hbe⟩) f (Finset.mem_filter.2 ⟨hf, hbf⟩) hne
    rcases hshare with h | h
    · exact this.1 h
    · exact this.2 h
  · intro H e he f hf hne
    rw [Finset.mem_filter] at he hf
    by_contra hcon
    have hshare : e.1 = f.1 ∨ e.2 = f.2 := by
      by_cases h1 : e.1 = f.1
      · exact Or.inl h1
      · right
        by_contra h2
        exact hcon ⟨h1, h2⟩
    have := H e he.1 f hf.1 hne hshare
    simp [bit, he.2, hf.2] at this
    norm_num at this

end ZetaAux360747

theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v M
  have hM : M = E.filter fun e => b e = true := rfl
  have hmatch := ZetaAux360747.match_iff E b
  have hsum := ZetaAux360747.sums E w p b
  rw [hM]
  constructor
  · rintro ⟨H, hv⟩
    refine ⟨hmatch.1 H, fun e f => OMA.S_mo_360747.bit (b e) * OMA.S_mo_360747.bit (b f),
      ?_, ?_⟩
    · intro e _ f _
      exact ZetaAux360747.cons_ok (b e) (b f)
    · rw [hv, hsum]
  · rintro ⟨H, y, hy, hv⟩
    refine ⟨hmatch.2 H, ?_⟩
    have hyy : ∀ e ∈ E, ∀ f ∈ E.erase e, y e f = OMA.S_mo_360747.bit (b e) * OMA.S_mo_360747.bit (b f) := by
      intro e he f hf
      obtain ⟨h0, h1, h2, h3⟩ := hy e he f hf
      exact ZetaAux360747.ypin h0 h1 h2 h3
    have : ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * y e f =
        ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * (OMA.S_mo_360747.bit (b e) * OMA.S_mo_360747.bit (b f)) := by
      refine Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun f hf => ?_))
      rw [hyy e he f hf]
    rw [hv, this, hsum]
