import OMAStatements.S_mo_218459

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  intro Pprev Pn P Aprev An A F _ _ _ _ _ _ _ i q δprev δn δ φ ιprev ιn πprev πn hi_inj
    hexact_iq hq_surj hδn_bij hδprev hδn hcomplex hprev hπprev_ιprev hπn_ιn hιprev_πn a
  constructor
  · intro ha
    obtain ⟨y, hy⟩ := hδn_bij.2 (πn a)
    obtain ⟨p, rfl⟩ := hq_surj y
    have hp : πn (δ p) = δn (q p) := congrArg (fun g => g p) hδn
    have h1 : πn (a - δ p) = 0 := by
      rw [map_sub, hp, hy, sub_self]
    obtain ⟨b, hb⟩ := (hιprev_πn _).1 h1
    have hφ : φ (δ p) = 0 := congrArg (fun g => g p) hcomplex
    have h2 : (φ.comp ιprev) b = 0 := by
      show φ (ιprev b) = 0
      rw [hb, map_sub, ha, hφ, sub_zero]
    obtain ⟨c, hc⟩ := (hprev b).1 h2
    refine ⟨p + i c, ?_⟩
    have hic : δ (i c) = ιprev (δprev c) := congrArg (fun g => g c) hδprev
    rw [map_add, hic]
    show δ p + ιprev (δprev c) = a
    rw [show δprev c = b from hc, hb]
    abel
  · rintro ⟨p, rfl⟩
    exact congrArg (fun g => g p) hcomplex
