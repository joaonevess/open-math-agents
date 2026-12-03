import OMAStatements.S_mo_227120

namespace ZetaAux
open OMA.S_mo_227120

theorem single_mem {A B : Type*} [DecidableEq A] [DecidableEq B] (points : Finset (A × B))
    (p : A × B) (hp : p ∈ points) : ({p} : Finset (A × B)) ∈ rectangles points := by
  unfold rectangles
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_powerset]
  refine ⟨⟨({p.1}, {p.2}), ⟨?_, ?_⟩, ?_⟩, Finset.singleton_nonempty _, ?_⟩
  · exact Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hp)
  · exact Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hp)
  · simp
  · exact Finset.singleton_subset_iff.2 hp

theorem singles_feasible {A B : Type*} [DecidableEq A] [DecidableEq B] (points : Finset (A × B))
    (partition : Bool) :
    (points.image (fun p => ({p} : Finset (A × B)))) ∈
      (rectangles points).powerset.filter (feasible points partition) := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact single_mem points p hp
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨r, ⟨p, hp, rfl⟩, hx⟩
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hp
    · intro hx
      exact ⟨{x}, ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩
  · intro _ r hr s hs hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
    have : p ≠ q := fun h => hne (by rw [h])
    simpa using this

theorem sizes_nonempty {A B : Type*} [DecidableEq A] [DecidableEq B] (points : Finset (A × B))
    (partition : Bool) : (sizes points partition).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (singles_feasible points partition)⟩

theorem part1 {A B : Type*} [DecidableEq A] [DecidableEq B] (points : Finset (A × B))
    (partition : Bool) :
    ∃ family ⊆ rectangles points, feasible points partition family ∧
      family.card = minimum points partition := by
  have hne := sizes_nonempty points partition
  have hm : minimum points partition = (sizes points partition).min' hne := by
    unfold minimum; rw [dif_pos hne]
  have hmem := Finset.min'_mem _ hne
  unfold sizes at hmem
  obtain ⟨family, hf, hc⟩ := Finset.mem_image.1 hmem
  rw [Finset.mem_filter, Finset.mem_powerset] at hf
  exact ⟨family, hf.1, hf.2, by rw [hc, hm]; rfl⟩

theorem part2 {A B : Type*} [DecidableEq A] [DecidableEq B] (points : Finset (A × B))
    (partition : Bool) (family : Finset (Finset (A × B)))
    (hr : ∀ r ∈ family, r.Nonempty ∧ ∃ a : Finset A, ∃ b : Finset B, r = a ×ˢ b)
    (hf : feasible points partition family) : minimum points partition ≤ family.card := by
  have hne := sizes_nonempty points partition
  have hm : minimum points partition = (sizes points partition).min' hne := by
    unfold minimum; rw [dif_pos hne]
  rw [hm]
  apply Finset.min'_le
  unfold sizes
  refine Finset.mem_image_of_mem _ ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hf⟩
  intro r hrf
  obtain ⟨hn, a, b, rfl⟩ := hr r hrf
  have hsub : a ×ˢ b ⊆ points := by
    rw [← hf.1]
    intro x hx
    exact Finset.mem_biUnion.2 ⟨_, hrf, hx⟩
  obtain ⟨hna, hnb⟩ := Finset.nonempty_product.1 hn
  unfold rectangles
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.2 ⟨(a, b), ?_, rfl⟩, hn, hsub⟩
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := hnb
    exact Finset.mem_image_of_mem _ (hsub (Finset.mk_mem_product hx hy))
  · intro y hy
    obtain ⟨x, hx⟩ := hna
    exact Finset.mem_image_of_mem _ (hsub (Finset.mk_mem_product hx hy))

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_227120.main :=
  fun points partition => ⟨ZetaAux.part1 points partition, fun family hr hf =>
    ZetaAux.part2 points partition family hr hf⟩
