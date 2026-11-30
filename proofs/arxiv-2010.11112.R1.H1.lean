import OMAReductions.R_arxiv_2010_11112_R1
import Mathlib

namespace A8Path

open OMA.S_arxiv_2010_11112

def pt (d a : ℕ) : Fin 2 → ℕ := ![a, d - a]

@[simp] lemma pt_zero (d a : ℕ) : pt d a 0 = a := rfl

@[simp] lemma pt_one (d a : ℕ) : pt d a 1 = d - a := rfl

lemma mem_verts {d : ℕ} {v : Fin 2 → ℕ} : v ∈ verts 2 d ↔ v 0 + v 1 = d := by
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨fun i => ?_, h⟩
    fin_cases i <;> simp
    all_goals omega

lemma pt_mem {d a : ℕ} (ha : a ≤ d) : pt d a ∈ verts 2 d :=
  mem_verts.mpr (by simp only [pt_zero, pt_one]; omega)

lemma eq_pt {d : ℕ} {v : Fin 2 → ℕ} (h : v 0 + v 1 = d) : v = pt d (v 0) := by
  funext i
  fin_cases i <;> simp [pt] <;> omega

lemma adj_iff {d : ℕ} {u v : Fin 2 → ℕ} (hu : u 0 + u 1 = d) (hv : v 0 + v 1 = d) :
    adj 2 d u v ↔ (u 0 = v 0 + 1 ∨ v 0 = u 0 + 1) := by
  simp only [adj, Fin.sum_univ_two]
  omega

lemma card_le (d : ℕ) (D : Finset (Fin 2 → ℕ)) (hD : IsDominating 2 d D) :
    d + 1 ≤ 3 * D.card := by
  classical
  let N : (Fin 2 → ℕ) → Finset (Fin 2 → ℕ) := fun u =>
    ({u 0 - 1, u 0, u 0 + 1} : Finset ℕ).image (pt d)
  have hcov : (Finset.range (d + 1)).image (pt d) ⊆ D.biUnion N := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at ha
    rw [Finset.mem_biUnion]
    rcases hD.2 (pt d a) (pt_mem (d := d) (a := a) (by omega)) with h | ⟨u, hu, huv⟩
    · refine ⟨pt d a, h, ?_⟩
      exact Finset.mem_image.mpr ⟨a, by simp, rfl⟩
    · refine ⟨u, hu, ?_⟩
      have hu' := mem_verts.mp (hD.1 hu)
      rw [adj_iff hu' (by simp only [pt_zero, pt_one]; omega)] at huv
      simp only [pt_zero] at huv
      refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have h1 : ((Finset.range (d + 1)).image (pt d)).card = d + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ h
    have := congrFun h 0
    simpa using this
  calc d + 1 = ((Finset.range (d + 1)).image (pt d)).card := h1.symm
    _ ≤ (D.biUnion N).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ D, (N u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ D, 3 := Finset.sum_le_sum fun u _ =>
        Finset.card_image_le.trans Finset.card_le_three
    _ = 3 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

def D0 (d : ℕ) : Finset (Fin 2 → ℕ) :=
  (Finset.range ((d + 3) / 3)).image (fun j => pt d (min (3 * j + 1) d))

lemma D0_card (d : ℕ) : (D0 d).card ≤ (d + 3) / 3 :=
  Finset.card_image_le.trans (by simp)

lemma D0_dom (d : ℕ) : IsDominating 2 d (D0 d) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact pt_mem (min_le_right _ _)
  · intro v hv
    have hv' := mem_verts.mp hv
    have hmem : pt d (min (3 * (v 0 / 3) + 1) d) ∈ D0 d :=
      Finset.mem_image.mpr ⟨v 0 / 3, by rw [Finset.mem_range]; omega, rfl⟩
    rcases (by omega : min (3 * (v 0 / 3) + 1) d = v 0 ∨ min (3 * (v 0 / 3) + 1) d = v 0 + 1 ∨
        min (3 * (v 0 / 3) + 1) d + 1 = v 0) with h | h | h
    · left
      rw [eq_pt hv', ← h]
      exact hmem
    · right
      refine ⟨_, hmem, ?_⟩
      rw [adj_iff (by simp only [pt_zero, pt_one]; omega) hv']
      simp only [pt_zero]
      omega
    · right
      refine ⟨_, hmem, ?_⟩
      rw [adj_iff (by simp only [pt_zero, pt_one]; omega) hv']
      simp only [pt_zero]
      omega

lemma D0_indep (d : ℕ) : IsIndep 2 d (D0 d) := by
  intro u hu w hw
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
  rw [Finset.mem_range] at hj hk
  rw [adj_iff (by simp only [pt_zero, pt_one]; omega) (by simp only [pt_zero, pt_one]; omega)]
  simp only [pt_zero]
  omega

end A8Path

open OMA.S_arxiv_2010_11112 in
theorem OMA.solution : OMA.R_arxiv_2010_11112_R1.H1 := by
  intro d
  have hlow : ∀ D, IsDominating 2 d D → (d + 3) / 3 ≤ D.card := fun D hD => by
    have := A8Path.card_le d D hD
    omega
  have hD0 : (A8Path.D0 d).card = (d + 3) / 3 :=
    le_antisymm (A8Path.D0_card d) (hlow _ (A8Path.D0_dom d))
  have hind : indDom 2 d = (d + 3) / 3 := by
    unfold indDom
    apply le_antisymm
    · exact Nat.sInf_le ⟨A8Path.D0 d, A8Path.D0_dom d, A8Path.D0_indep d, hD0⟩
    · apply le_csInf
      · exact ⟨(d + 3) / 3, A8Path.D0 d, A8Path.D0_dom d, A8Path.D0_indep d, hD0⟩
      rintro k ⟨D, hD, -, rfl⟩
      exact hlow D hD
  have hgam : gamma 2 d = (d + 3) / 3 := by
    unfold gamma
    apply le_antisymm
    · exact Nat.sInf_le ⟨A8Path.D0 d, A8Path.D0_dom d, hD0⟩
    · apply le_csInf
      · exact ⟨(d + 3) / 3, A8Path.D0 d, A8Path.D0_dom d, hD0⟩
      rintro k ⟨D, hD, rfl⟩
      exact hlow D hD
  rw [hind, hgam]
