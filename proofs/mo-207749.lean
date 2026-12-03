import OMAStatements.S_mo_207749
import Mathlib

namespace Z207749

def K {α : Type} [LE α] (a b c d : α) : Prop :=
  a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ c ≤ d ∧ ¬ d ≤ c ∧ ¬ c ≤ a ∧ ¬ c ≤ b ∧
    ¬ d ≤ a ∧ ¬ d ≤ b

def Nn {α : Type} [LE α] (a b c d : α) : Prop :=
  a ≤ b ∧ c ≤ b ∧ c ≤ d ∧ ¬ b ≤ a ∧ ¬ b ≤ c ∧ ¬ d ≤ c ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ a ≤ d ∧
    ¬ d ≤ a ∧ ¬ b ≤ d ∧ ¬ d ≤ b

def Forb (α : Type) [LE α] : Prop :=
  (∃ a b c d : α, K a b c d) ∨ (∃ a b c d : α, Nn a b c d)

theorem forb_empty (α : Type) [LE α] [IsEmpty α] : ¬ Forb α := by
  rintro (⟨a, _⟩ | ⟨a, _⟩) <;> exact isEmptyElim a

theorem forb_iso {α β : Type} [PartialOrder α] [PartialOrder β] (e : α ≃o β) (h : Forb β) :
    Forb α := by
  rcases h with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
  · exact Or.inl ⟨e.symm a, e.symm b, e.symm c, e.symm d, by simpa only [K, OrderIso.le_iff_le] using h⟩
  · exact Or.inr ⟨e.symm a, e.symm b, e.symm c, e.symm d, by simpa only [Nn, OrderIso.le_iff_le] using h⟩

theorem forb_sum {α β : Type} [PartialOrder α] [PartialOrder β] (h : Forb (α ⊕ β)) :
    Forb α ∨ Forb β := by
  rcases h with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
  · rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d
    all_goals first
      | (simp [K] at h; done)
      | exact Or.inl (Or.inl ⟨a, b, c, d, by simpa only [K, Sum.inl_le_inl_iff] using h⟩)
      | exact Or.inr (Or.inl ⟨a, b, c, d, by simpa only [K, Sum.inr_le_inr_iff] using h⟩)
  · rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d
    all_goals first
      | (simp [Nn] at h; done)
      | exact Or.inl (Or.inr ⟨a, b, c, d, by simpa only [Nn, Sum.inl_le_inl_iff] using h⟩)
      | exact Or.inr (Or.inr ⟨a, b, c, d, by simpa only [Nn, Sum.inr_le_inr_iff] using h⟩)

theorem forb_top {α : Type} [PartialOrder α] (h : Forb (WithTop α)) : Forb α := by
  rcases h with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
  · induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
      induction c using WithTop.recTopCoe <;> induction d using WithTop.recTopCoe
    all_goals first
      | (simp [K] at h; done)
      | exact Or.inl ⟨_, _, _, _, by simpa only [K, WithTop.coe_le_coe] using h⟩
  · induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
      induction c using WithTop.recTopCoe <;> induction d using WithTop.recTopCoe
    all_goals first
      | (simp [Nn] at h; done)
      | exact Or.inr ⟨_, _, _, _, by simpa only [Nn, WithTop.coe_le_coe] using h⟩

theorem forb_bot {α : Type} [PartialOrder α] (h : Forb (WithBot α)) : Forb α := by
  rcases h with ⟨a, b, c, d, h⟩ | ⟨a, b, c, d, h⟩
  · induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
      induction c using WithBot.recBotCoe <;> induction d using WithBot.recBotCoe
    all_goals first
      | (simp [K] at h; done)
      | exact Or.inl ⟨_, _, _, _, by simpa only [K, WithBot.coe_le_coe] using h⟩
  · induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
      induction c using WithBot.recBotCoe <;> induction d using WithBot.recBotCoe
    all_goals first
      | (simp [Nn] at h; done)
      | exact Or.inr ⟨_, _, _, _, by simpa only [Nn, WithBot.coe_le_coe] using h⟩

theorem mainproof :
    ∃ C : (α : Type) → PartialOrder α → Prop,
      (∀ (α : Type) [PartialOrder α], IsEmpty α → C α inferInstance) ∧
      (∀ (α β : Type) [PartialOrder α] [PartialOrder β], (α ≃o β) →
        C α inferInstance → C β inferInstance) ∧
      (∀ (α β : Type) [PartialOrder α] [PartialOrder β],
        C α inferInstance → C β inferInstance → C (α ⊕ β) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α], C α inferInstance → C (WithTop α) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α], C α inferInstance → C (WithBot α) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α] (a b c d : α),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) →
        (∀ x y, x ≤ y ↔ x = y ∨ ((x = a ∨ x = b) ∧ (y = c ∨ y = d))) →
        ¬ C α inferInstance) ∧
      (∀ (α : Type) [PartialOrder α] (a b c d : α),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) →
        (∀ x y, x ≤ y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = c ∧ y = b) ∨ (x = c ∧ y = d)) →
        ¬ C α inferInstance) := by
  refine ⟨fun α inst => ¬ @Forb α inst.toLE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ _
    exact forb_empty α
  · intro α β _ _ e hα hβ
    exact hα (forb_iso e hβ)
  · intro α β _ _ hα hβ h
    rcases forb_sum h with h | h
    · exact hα h
    · exact hβ h
  · intro α _ hα h
    exact hα (forb_top h)
  · intro α _ hα h
    exact hα (forb_bot h)
  · intro α _ a b c d hab hac had hbc hbd hcd _ h hC
    exact hC (Or.inl ⟨a, b, c, d, by
      simp [K, h, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm,
        hcd, hcd.symm]⟩)
  · intro α _ a b c d hab hac had hbc hbd hcd _ h hC
    exact hC (Or.inr ⟨a, b, c, d, by
      simp [Nn, h, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm,
        hcd, hcd.symm]⟩)

end Z207749

theorem OMA.solution : type_of% @OMA.S_mo_207749.main := Z207749.mainproof
