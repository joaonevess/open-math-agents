import OMAStatements.S_arxiv_2008_13423

namespace ZetaAux

variable {G : Type} [Group G]

lemma conj_iff (A H : Subgroup G) (hA : A.Normal) {b : G} (hb : b ∈ H) (m : G) :
    m ∈ H ⊓ A ↔ b * m * b⁻¹ ∈ H ⊓ A := by
  constructor
  · intro hm
    exact ⟨H.mul_mem (H.mul_mem hb hm.1) (H.inv_mem hb), hA.conj_mem m hm.2 b⟩
  · intro hm
    have h1 : b⁻¹ * (b * m * b⁻¹) * b ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem hb) hm.1) hb
    have h2 : b⁻¹ * (b * m * b⁻¹) * b⁻¹⁻¹ ∈ A := hA.conj_mem _ hm.2 b⁻¹
    have e : b⁻¹ * (b * m * b⁻¹) * b = m := by group
    have e' : b⁻¹ * (b * m * b⁻¹) * b⁻¹⁻¹ = m := by group
    rw [e] at h1
    rw [e'] at h2
    exact ⟨h1, h2⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13423.main := by
  intro G _ A B H hA hAB hABtop hBH hcomm
  have hmem : ∀ g : G, ∃ y ∈ A, ∃ z ∈ B, y * z = g := by
    intro g
    have : g ∈ A ⊔ B := by rw [hABtop]; exact Subgroup.mem_top g
    exact (@Subgroup.mem_sup_of_normal_left _ _ A B hA g).mp this
  obtain ⟨N, hN⟩ : ∃ N : Subgroup G,
      N = Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ⊓ A := ⟨_, rfl⟩
  rw [← hN] at hcomm ⊢
  have hxN : ∀ {x : G}, x ∈ N →
      x ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) ∧ x ∈ A := by
    intro x hx
    rw [hN] at hx
    exact hx
  have fwd : ∀ x ∈ N, ∀ h ∈ H, x * h * x⁻¹ ∈ H := by
    intro x hx h hh
    obtain ⟨y, hy, z, hz, rfl⟩ := hmem h
    have hzH : z ∈ H := hBH hz
    have hyH : y ∈ H := by
      have := H.mul_mem hh (H.inv_mem hzH)
      simpa using this
    have h1 : x * y * x⁻¹ ∈ H ⊓ A :=
      (Subgroup.mem_normalizer_iff.mp (hxN hx).1 y).mp ⟨hyH, hy⟩
    have h2 : x * z * x⁻¹ * z⁻¹ ∈ H := hcomm x hx z hz
    have h3 : x * z * x⁻¹ ∈ H := by
      have := H.mul_mem h2 hzH
      simpa using this
    have e : x * (y * z) * x⁻¹ = (x * y * x⁻¹) * (x * z * x⁻¹) := by group
    rw [e]
    exact H.mul_mem h1.1 h3
  have hBnorm : ∀ b ∈ B, b ∈ Subgroup.normalizer (H : Set G) :=
    fun b hb => Subgroup.le_normalizer (hBH hb)
  have conjN : ∀ b ∈ B, ∀ n ∈ N, b * n * b⁻¹ ∈ N := by
    intro b hb n hn
    have hbH := hBH hb
    have hT : b * n * b⁻¹ ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro m
      have i1 := ZetaAux.conj_iff A H hA (H.inv_mem hbH) m
      have i2 := Subgroup.mem_normalizer_iff.mp (hxN hn).1 (b⁻¹ * m * b⁻¹⁻¹)
      have i3 := ZetaAux.conj_iff A H hA hbH (n * (b⁻¹ * m * b⁻¹⁻¹) * n⁻¹)
      have e : b * (n * (b⁻¹ * m * b⁻¹⁻¹) * n⁻¹) * b⁻¹ =
          (b * n * b⁻¹) * m * (b * n * b⁻¹)⁻¹ := by
        group
      rw [e] at i3
      exact i1.trans (i2.trans i3)
    rw [hN]
    exact ⟨hT, hA.conj_mem n (hxN hn).2 b⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn
      exact conjN b hb n hn
    · intro hn
      have := conjN b⁻¹ (B.inv_mem hb) _ hn
      have e : b⁻¹ * (b * n * b⁻¹) * b⁻¹⁻¹ = n := by group
      rwa [e] at this
  · rw [eq_bot_iff]
    intro x hx
    have : x ∈ A ⊓ B := ⟨(hxN hx.1).2, hx.2⟩
    rw [hAB] at this
    exact this
  · apply le_antisymm
    · intro g hg
      obtain ⟨y, hy, z, hz, rfl⟩ := hmem g
      have hzN : z ∈ Subgroup.normalizer (H : Set G) := hBnorm z hz
      have hyN : y ∈ Subgroup.normalizer (H : Set G) := by
        have := mul_mem hg (inv_mem hzN)
        simpa using this
      have hyNA : y ∈ N := by
        have hT : y ∈ Subgroup.normalizer ((H ⊓ A : Subgroup G) : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro m
          have hH := Subgroup.mem_normalizer_iff.mp hyN m
          have hA' : m ∈ A ↔ y * m * y⁻¹ ∈ A := by
            constructor
            · intro h
              exact hA.conj_mem m h y
            · intro h
              have := hA.conj_mem _ h y⁻¹
              have e : y⁻¹ * (y * m * y⁻¹) * y⁻¹⁻¹ = m := by group
              rwa [e] at this
          exact ⟨fun h => ⟨hH.mp h.1, hA'.mp h.2⟩, fun h => ⟨hH.mpr h.1, hA'.mpr h.2⟩⟩
        rw [hN]
        exact ⟨hT, hy⟩
      exact Subgroup.mul_mem_sup hyNA hz
    · apply sup_le
      · intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro h
        refine ⟨fun hh => fwd x hx h hh, fun hh => ?_⟩
        have := fwd x⁻¹ (inv_mem hx) _ hh
        have e : x⁻¹ * (x * h * x⁻¹) * x⁻¹⁻¹ = h := by group
        rwa [e] at this
      · intro b hb
        exact hBnorm b hb
