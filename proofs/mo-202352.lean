import OMAStatements.S_mo_202352

open OMA.S_mo_202352

namespace ZAux

theorem lineRank_mono (A : Finset ℕ) {a a' : ℕ} (ha : a ∈ A) (h : a < a') :
    lineRank A a < lineRank A a' := by
  unfold lineRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [ha, h], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩

theorem lineRank_image {m : ℕ} (r : Fin m → ℕ) (hr : StrictMono r) (i : Fin m) :
    lineRank (Finset.univ.image r) (r i) = i.val := by
  unfold lineRank
  have h1 : (Finset.univ.image r).filter (· < r i) = (Finset.univ.filter (· < i)).image r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, hr.lt_iff_lt.1 h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, hr ha⟩
  have h2 : (Finset.univ.filter (· < i)) = Finset.Iio i := by
    ext x; simp
  rw [h1, Finset.card_image_of_injective _ hr.injective, h2, Fin.card_Iio]

theorem card_eq (A : Finset ℕ) (k : ℕ) (hlow : ∀ a ∈ A, lineRank A a < k)
    (hsurj : ∀ i < k, ∃ a ∈ A, lineRank A a = i) : A.card = k := by
  have hinj : Set.InjOn (lineRank A) A := by
    intro a ha b hb h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (lineRank_mono A ha hlt).ne
    · exact absurd h (lineRank_mono A hb hlt).ne'
  have himg : A.image (lineRank A) = Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hlow a ha
    · intro hx
      exact hsurj x hx
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

theorem exists_emb (A : Finset ℕ) (k : ℕ) (hA : A.card = k) :
    ∃ r : Fin k → ℕ, StrictMono r ∧ A = Finset.univ.image r := by
  refine ⟨A.orderEmbOfFin hA, (A.orderEmbOfFin hA).strictMono, ?_⟩
  ext x
  constructor
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin hA) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.orderEmbOfFin_mem A hA i

theorem fwd (D : Finset (ℕ × ℕ)) (k l : ℕ) (P : Finset (Fin k × Fin l)) (hP : Trimmed P)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ D) (A B : Finset ℕ) (hAd : A = S.image Prod.fst)
    (hBd : B = S.image Prod.snd)
    (hc : S.image (fun p => (lineRank A p.1, lineRank B p.2)) = toCells P) :
    ContainsPattern D P := by
  have hmem : ∀ i j, (i, j) ∈ P → ∃ p ∈ S, lineRank A p.1 = i.val ∧ lineRank B p.2 = j.val := by
    intro i j hij
    have : ((i.val, j.val) : ℕ × ℕ) ∈ S.image (fun p => (lineRank A p.1, lineRank B p.2)) := by
      rw [hc]; exact Finset.mem_image_of_mem _ hij
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 this
    exact ⟨p, hp, congrArg Prod.fst hpe, congrArg Prod.snd hpe⟩
  have hp1 : ∀ p ∈ S, ∃ i j, (i, j) ∈ P ∧ lineRank A p.1 = i.val ∧ lineRank B p.2 = j.val := by
    intro p hp
    have : (lineRank A p.1, lineRank B p.2) ∈ toCells P := by
      rw [← hc]; exact Finset.mem_image_of_mem _ hp
    obtain ⟨⟨i, j⟩, hij, he⟩ := Finset.mem_image.1 this
    exact ⟨i, j, hij, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  have hlowA : ∀ a ∈ A, lineRank A a < k := by
    intro a ha
    rw [hAd] at ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i, j, _, h1, _⟩ := hp1 p hp
    rw [h1]; exact i.isLt
  have hlowB : ∀ b ∈ B, lineRank B b < l := by
    intro b hb
    rw [hBd] at hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨i, j, _, _, h2⟩ := hp1 p hp
    rw [h2]; exact j.isLt
  have hsurjA : ∀ i < k, ∃ a ∈ A, lineRank A a = i := by
    intro i hi
    obtain ⟨j, hj⟩ := hP.1 ⟨i, hi⟩
    obtain ⟨p, hp, h1, _⟩ := hmem _ _ hj
    exact ⟨p.1, by rw [hAd]; exact Finset.mem_image_of_mem _ hp, h1⟩
  have hsurjB : ∀ j < l, ∃ b ∈ B, lineRank B b = j := by
    intro j hj
    obtain ⟨i, hi⟩ := hP.2 ⟨j, hj⟩
    obtain ⟨p, hp, _, h2⟩ := hmem _ _ hi
    exact ⟨p.2, by rw [hBd]; exact Finset.mem_image_of_mem _ hp, h2⟩
  obtain ⟨r, hr, hAr⟩ := exists_emb A k (card_eq A k hlowA hsurjA)
  obtain ⟨c, hc', hBc⟩ := exists_emb B l (card_eq B l hlowB hsurjB)
  have hrA : ∀ i, lineRank A (r i) = i.val := by
    intro i; rw [hAr]; exact lineRank_image r hr i
  have hcB : ∀ j, lineRank B (c j) = j.val := by
    intro j; rw [hBc]; exact lineRank_image c hc' j
  refine ⟨r, c, hr, hc', ?_⟩
  intro i j hij
  obtain ⟨p, hp, h1, h2⟩ := hmem i j hij
  have hpA : p.1 ∈ A := by rw [hAd]; exact Finset.mem_image_of_mem _ hp
  have hpB : p.2 ∈ B := by rw [hBd]; exact Finset.mem_image_of_mem _ hp
  rw [hAr] at hpA
  rw [hBc] at hpB
  obtain ⟨i', _, hi'⟩ := Finset.mem_image.1 hpA
  obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 hpB
  have e1 : i' = i := by
    apply Fin.ext
    rw [← hrA i', hi', h1]
  have e2 : j' = j := by
    apply Fin.ext
    rw [← hcB j', hj', h2]
  subst e1 e2
  have : p = (r i', c j') := Prod.ext hi'.symm hj'.symm
  rw [← this]
  exact hS hp

theorem bwd (D : Finset (ℕ × ℕ)) (k l : ℕ) (P : Finset (Fin k × Fin l)) (hP : Trimmed P)
    (h : ContainsPattern D P) : ∃ S : Finset (ℕ × ℕ), S ⊆ D ∧ compress S = toCells P := by
  obtain ⟨r, c, hr, hc, h⟩ := h
  refine ⟨P.image (fun p => (r p.1, c p.2)), ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    exact h i j hij
  · have hA : (P.image (fun p => (r p.1, c p.2))).image Prod.fst = Finset.univ.image r := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj⟩ := hP.1 i
        exact Finset.mem_image_of_mem Prod.fst
          (Finset.mem_image_of_mem (fun p : Fin k × Fin l => (r p.1, c p.2)) hj)
    have hB : (P.image (fun p => (r p.1, c p.2))).image Prod.snd = Finset.univ.image c := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · intro hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨i, hi⟩ := hP.2 j
        exact Finset.mem_image_of_mem Prod.snd
          (Finset.mem_image_of_mem (fun p : Fin k × Fin l => (r p.1, c p.2)) hi)
    unfold compress toCells
    rw [hA, hB, Finset.image_image]
    apply Finset.image_congr
    intro p _
    simp only [Function.comp]
    rw [lineRank_image r hr, lineRank_image c hc]

theorem yng (D : Finset (ℕ × ℕ)) (hD : IsYoungDiagram D) (k l : ℕ) (P : Finset (Fin k × Fin l)) :
    ContainsPattern D P ↔ toCells P ⊆ D := by
  have le_of_sm : ∀ {m : ℕ} (r : Fin m → ℕ), StrictMono r → ∀ i : Fin m, i.val ≤ r i := by
    intro m r hr i
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 : r ⟨n, by omega⟩ < r ⟨n + 1, hn⟩ := hr (by simp [Fin.lt_def])
      have := ih (by omega)
      simp only at this ⊢
      omega
  constructor
  · rintro ⟨r, c, hr, hc, h⟩ x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    exact hD (h i j hij) (le_of_sm r hr i) (le_of_sm c hc j)
  · intro h
    refine ⟨fun i => i.val, fun j => j.val, Fin.val_strictMono, Fin.val_strictMono, ?_⟩
    intro i j hij
    exact h (Finset.mem_image_of_mem _ hij)

end ZAux

theorem OMA.solution : type_of% @OMA.S_mo_202352.main := by
  intro D k l P hP
  refine ⟨⟨?_, ZAux.bwd D k l P hP⟩, fun hD => ZAux.yng D hD k l P⟩
  rintro ⟨S, hS, hc⟩
  exact ZAux.fwd D k l P hP S hS _ _ rfl rfl hc
