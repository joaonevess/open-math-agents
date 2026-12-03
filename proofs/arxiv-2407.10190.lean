import OMAStatements.S_arxiv_2407_10190

namespace ZetaAux

open Ordinal

universe u

theorem exists_last (α : Ordinal.{u}) (hα : 0 < α) : ∃ γ δ : Ordinal.{u}, α = γ + ω ^ δ := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    have hα0 : α ≠ 0 := hα.ne'
    set e := Ordinal.log ω α with he
    have hle : ω ^ e ≤ α := Ordinal.opow_log_le_self ω hα0
    have hlt : α < ω ^ (e + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
    have hpos : 0 < ω ^ e := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hdm := Ordinal.div_add_mod α (ω ^ e)
    have hr : α % ω ^ e < ω ^ e := Ordinal.mod_lt _ hpos.ne'
    have hq : α / ω ^ e < ω := by
      rw [← Ordinal.lt_mul_iff_div_lt hpos.ne', ← Ordinal.opow_add_one]
      exact hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq
    rcases eq_or_ne (α % ω ^ e) 0 with h0 | h0
    · rw [h0, add_zero] at hdm
      rcases n with _ | m
      · exact absurd (by simpa [hn] using hdm.symm) hα0
      · refine ⟨ω ^ e * (m : Ordinal), e, ?_⟩
        have h1 : α = ω ^ e * ((m + 1 : ℕ) : Ordinal) := by rw [← hn]; exact hdm.symm
        exact h1.trans (by rw [Nat.cast_succ, mul_add, mul_one])
    · have hrpos : 0 < α % ω ^ e := pos_iff_ne_zero.mpr h0
      obtain ⟨γ', δ', h'⟩ := ih (α % ω ^ e) (hr.trans_le hle) hrpos
      refine ⟨ω ^ e * (α / ω ^ e) + γ', δ', ?_⟩
      rw [add_assoc, ← h', hdm]

theorem mul_mult_iff (α β : Ordinal.{u}) :
    OMA.S_arxiv_2407_10190.IsMultiple α (ω ^ β) ↔ ∃ γ δ : Ordinal.{u}, α = γ + ω ^ δ ∧ β ≤ δ := by
  have hpos : 0 < ω ^ β := Ordinal.opow_pos _ Ordinal.omega0_pos
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨γ₁, ε, h⟩ := exists_last γ hγ
    refine ⟨ω ^ β * γ₁, β + ε, ?_, le_self_add⟩
    rw [h, mul_add, Ordinal.opow_add]
  · rintro ⟨γ, δ, rfl, hβδ⟩
    have hdm := Ordinal.div_add_mod γ (ω ^ β)
    have hr : γ % ω ^ β < ω ^ β := Ordinal.mod_lt _ hpos.ne'
    have hδ : ω ^ δ = ω ^ β * ω ^ (δ - β) := by
      rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hβδ]
    have hle : ω ^ β ≤ ω ^ δ := Ordinal.opow_le_opow_right Ordinal.omega0_pos hβδ
    have habs : γ % ω ^ β + ω ^ δ = ω ^ δ := Ordinal.add_of_omega0_opow_le hr hle
    refine ⟨γ / ω ^ β + ω ^ (δ - β), ?_, ?_⟩
    · exact lt_of_le_of_lt zero_le
        (lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos))
    · calc γ + ω ^ δ = (ω ^ β * (γ / ω ^ β) + γ % ω ^ β) + ω ^ δ := by rw [hdm]
        _ = ω ^ β * (γ / ω ^ β) + (γ % ω ^ β + ω ^ δ) := add_assoc _ _ _
        _ = ω ^ β * (γ / ω ^ β) + ω ^ δ := by rw [habs]
        _ = ω ^ β * (γ / ω ^ β) + ω ^ β * ω ^ (δ - β) := by rw [← hδ]
        _ = ω ^ β * (γ / ω ^ β + ω ^ (δ - β)) := (mul_add _ _ _).symm

theorem cor_mult (α₁ α₂ β : Ordinal.{u}) (h2 : 0 < α₂) :
    OMA.S_arxiv_2407_10190.IsMultiple (α₁ + α₂) (ω ^ β) ↔
      OMA.S_arxiv_2407_10190.IsMultiple α₂ (ω ^ β) := by
  have hpos : 0 < ω ^ β := Ordinal.opow_pos _ Ordinal.omega0_pos
  constructor
  · rintro ⟨m, hm, hEq⟩
    have hdm := Ordinal.div_add_mod α₁ (ω ^ β)
    have hr : α₁ % ω ^ β < ω ^ β := Ordinal.mod_lt _ hpos.ne'
    have hqm : α₁ / ω ^ β ≤ m := by
      have : ω ^ β * (α₁ / ω ^ β) ≤ ω ^ β * m := by
        calc ω ^ β * (α₁ / ω ^ β) ≤ ω ^ β * (α₁ / ω ^ β) + α₁ % ω ^ β := le_self_add
          _ = α₁ := hdm
          _ ≤ α₁ + α₂ := le_self_add
          _ = ω ^ β * m := hEq
      by_contra hcon
      exact absurd (mul_lt_mul_of_pos_left (not_le.mp hcon) hpos) (not_lt.mpr this)
    have hm' : m = α₁ / ω ^ β + (m - α₁ / ω ^ β) := (Ordinal.add_sub_cancel_of_le hqm).symm
    have h3 : α₁ % ω ^ β + α₂ = ω ^ β * (m - α₁ / ω ^ β) := by
      have : ω ^ β * (α₁ / ω ^ β) + (α₁ % ω ^ β + α₂)
          = ω ^ β * (α₁ / ω ^ β) + ω ^ β * (m - α₁ / ω ^ β) := by
        rw [← add_assoc, hdm, hEq, ← mul_add, ← hm']
      exact add_left_cancel this
    have hmpos : 0 < m - α₁ / ω ^ β := by
      rcases eq_or_ne (m - α₁ / ω ^ β) 0 with h | h
      · rw [h, mul_zero] at h3
        have : α₂ = 0 := by
          have := (add_eq_zero_iff.mp h3).2
          exact this
        exact absurd this h2.ne'
      · exact pos_iff_ne_zero.mpr h
    have hα₂ : ω ^ β ≤ α₂ := by
      by_contra hlt
      have hlt' : α₂ < ω ^ β := not_le.mp hlt
      have hsum : α₁ % ω ^ β + α₂ < ω ^ β := isPrincipal_add_omega0_opow β hr hlt'
      have : ω ^ β ≤ ω ^ β * (m - α₁ / ω ^ β) := by
        calc ω ^ β = ω ^ β * 1 := (mul_one _).symm
          _ ≤ ω ^ β * (m - α₁ / ω ^ β) := mul_le_mul_right (Order.one_le_iff_pos.mpr hmpos) _
      rw [← h3] at this
      exact absurd (hsum.trans_le this) (lt_irrefl _)
    refine ⟨m - α₁ / ω ^ β, hmpos, ?_⟩
    rw [← h3, Ordinal.add_of_omega0_opow_le hr hα₂]
  · intro h
    obtain ⟨γ, δ, hγ, hβδ⟩ := (mul_mult_iff α₂ β).mp h
    exact (mul_mult_iff (α₁ + α₂) β).mpr ⟨α₁ + γ, δ, by rw [hγ, add_assoc], hβδ⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_10190.main :=
  ⟨ZetaAux.mul_mult_iff, ZetaAux.cor_mult⟩
