import OMAStatements.S_mo_237475

open OMA.S_mo_237475

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  · intro q a b
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  · intro a b
    funext i
    fin_cases i <;> simp [bracket] <;> ring
  · intro a b c
    funext i
    fin_cases i <;> simp [bracket]
  · refine ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ?_⟩
    intro h
    have := congrFun h 2
    simp [bracket] at this
  · intro a b c
    simp [pairing]
    ring
  · intro q a b
    simp [pairing]
    ring
  · intro a b
    simp [pairing]
    ring
  · intro a b c
    simp [pairing, bracket]
    ring
  · intro a b ha hb
    obtain ⟨_, _, h5⟩ := ha
    obtain ⟨_, _, h5'⟩ := hb
    simp [Left, bracket, h5, h5']
  · intro a b ha hb
    obtain ⟨h0, h1, _⟩ := ha
    obtain ⟨h0', h1', _⟩ := hb
    simp [Right, bracket, h0, h1, h0', h1']
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ?_, ?_, ?_⟩
    · simp [Left]
    · simp [Right]
    · funext i
      fin_cases i <;> simp
  · intro a ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩
    funext i
    fin_cases i <;> simp [*]
  · intro a
    constructor
    · intro h
      have h0 := h ![1, 0, 0, 0, 0, 0] (by simp [Left])
      have h1 := h ![0, 1, 0, 0, 0, 0] (by simp [Left])
      have h2 := h ![0, 0, 1, 0, 0, 0] (by simp [Left])
      simp [pairing] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h3, h4, h5⟩ b ⟨hb3, hb4, hb5⟩
      simp [pairing, h3, h4, h5, hb3, hb4, hb5]
  · intro a
    constructor
    · intro h
      have h0 := h ![0, 0, 0, 1, 0, 0] (by simp [Right])
      have h1 := h ![0, 0, 0, 0, 1, 0] (by simp [Right])
      have h2 := h ![0, 0, 0, 0, 0, 1] (by simp [Right])
      simp [pairing] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩ b ⟨hb0, hb1, hb2⟩
      simp [pairing, h0, h1, h2, hb0, hb1, hb2]
