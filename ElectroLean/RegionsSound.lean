import ElectroLean.Regions
/-! # Soundness of region inference: every solution lies in some inferred region -/
namespace ElectroLean
open Itv

theorem mem_recip {r : Rat} {R : Itv} (h0 : 0 < R.lo) (h : r ∈ R) : 1 / r ∈ R.recip := by
  rw [mem_def] at h
  exact ⟨Itv.div_le_div (by grind) (by grind) (by grind), Itv.div_le_div (by grind) h0 (by grind)⟩

/-- The port itself, as a probe. -/
theorem has_port {w : Win} {b : Bool} {V I : Rat} (hw : V ∈ w) (hb : b = true → w.lo < V) (h0 : 0 ≤ V) :
    (Probe.mk w b (some ⟨.pt 0, .pt 1, .pt 0⟩)).Has V I V :=
  ⟨hw, hb, fun x hx => by cases hx; exact ⟨0, 1, 0, mem_pt 0, mem_pt 1, mem_pt 0, by grind⟩, h0⟩
theorem has_current {w : Win} {b : Bool} {V I : Rat} (hw : I ∈ w) (hb : b = true → w.lo < I)
    (h0 : 0 ≤ I) : (Probe.mk w b (some ⟨.pt 1, .pt 0, .pt 0⟩)).Has V I I :=
  ⟨hw, hb, fun x hx => by cases hx; exact ⟨1, 0, 0, mem_pt 1, mem_pt 0, mem_pt 0, by grind⟩, h0⟩

theorem has_below {vc : Itv} {vcc V I : Rat} {w : Win} {b : Bool} (hvc : vcc ∈ vc) (hw : vcc - V ∈ w)
    (hb : b = true → w.lo < vcc - V) (h0 : 0 ≤ vcc - V) :
    (Probe.mk w b (some ⟨.pt 0, .pt (-1), vc⟩)).Has V I (vcc - V) :=
  ⟨hw, hb, fun x hx => by cases hx; exact ⟨0, -1, vcc, mem_pt 0, mem_pt _, hvc, by grind⟩, h0⟩

theorem regions_diodeS {d : Diode} (hd : d.Valid) {R : Region} {V1 V2 I : Rat} {T : Trace}
    (hR : R.Has V1 I T) (h : d.law (V1 - V2) I) (hV : 0 ≤ V2) :
    ∃ R' ∈ R.viaDiodeS d, R'.Has V2 I (T ++ [[V1 - V2, I]]) := by
  have hw := hR
  obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, -, h0, h1⟩ := hR
  have mk : ∀ (dv : Itv) (di : Win) (b : Bool), V1 - V2 ∈ dv → I ∈ di → (b = true → di.lo < I) →
      0 ≤ V1 - V2 →
      Region.Has { R with e := R.e.add dv.neg, v := ⟨rmax 0 (R.v.lo - dv.hi), R.v.hi - dv.lo⟩,
                          i := R.i.inter di, ps := R.mapProbes (·.drop (.pt 1) (.pt 0) dv) ++
                            [[{ w := .ofItv dv }, ⟨di, b, some ⟨.pt 1, .pt 0, .pt 0⟩⟩]] }
        V2 I (T ++ [[V1 - V2, I]]) := by
    intro dv di b hdv hdi hb hd0
    refine ⟨E + -(V1 - V2), Z, mem_add hE (mem_neg hdv), hZ, hZ0, by grind, ?_,
      Win.mem_inter hi hdi, All2.snoc ⟨Probe.has_win (Win.mem_ofItv hdv) hd0,
        has_current hdi hb h1, trivial⟩ (Region.fits_mapProbes hw fun p q h =>
          Probe.has_drop h (mem_pt 1) (mem_pt 0) hdv (by grind) (by grind)), hV, h1⟩
    simp only [mem_def, rmax] at *; grind
  simp only [Diode.law] at h
  simp only [Region.viaDiodeS, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h
  · exact ⟨_, .inl rfl, mk _ _ _ ⟨h.1, h.2.1⟩ (ofItv_mem' h.2.2.1 h.2.2.2) (by simp) h.1⟩
  · exact ⟨_, .inr (.inl rfl), mk _ _ _ ⟨h.1, h.2.1⟩ (ofItv_mem' h.2.2.1 h.2.2.2) (by simp)
      (Rat.le_trans hd.1 h.1)⟩
  · refine ⟨_, .inr (.inr rfl), mk _ _ _ ⟨h.1, ?_⟩ (from_mem (by grind)) (fun _ => h.2) h.1⟩
    rw [mem_def] at hv; grind
  · grind

/-- Probes behind a clamp. -/
theorem has_clampProbes {Q : Region} {V I1 I2 : Rat} {T : Trace} (h : Q.Has V I1 T) {di : Win} {b : Bool}
    (hdi : I1 - I2 ∈ di) (hb : b = true → di.lo < I1 - I2) (h0 : 0 ≤ I1 - I2) (hI : 0 ≤ I2) :
    Fits V I2 (Q.clampProbes di b) (T ++ [[V, I1 - I2]]) := by
  have hw := h
  obtain ⟨_, _, _, _, _, _, _, hi, -, hV, _⟩ := h
  have hk : I1 - I2 ∈ (match Q.i.hi with | some h => di.cap h | none => di) := by
    split
    · rename_i m hm; exact Win.mem_cap hdi (by have := hi.2 m hm; grind)
    · exact hdi
  have hlo : (match Q.i.hi with | some h => di.cap h | none => di).lo = di.lo := by split <;> rfl
  refine All2.snoc ⟨has_port ⟨hV, by simp⟩ (by simp) hV, ⟨hk, fun e => by have h := hb e; rw [← hlo] at h; exact h, ?_, h0⟩,
    trivial⟩ (Region.fits_mapProbes hw fun p q h => Probe.has_tap h (mem_pt 0) hk (by grind))
  intro x hx
  simp only [Option.map_eq_some_iff] at hx
  obtain ⟨m, hm, rfl⟩ := hx
  exact ⟨-1, 0, I1, mem_pt _, mem_pt _, ⟨hi.1, hi.2 m hm⟩, by grind⟩

theorem regions_diodeP {d : Diode} (hd : d.Valid) {R : Region} {V I1 I2 : Rat} {T : Trace}
    (hR : R.Has V I1 T) (h : d.law V (I1 - I2)) (hV : 0 ≤ V) (hI : 0 ≤ I2) :
    ∃ R' ∈ R.viaDiodeP d, R'.Has V I2 (T ++ [[V, I1 - I2]]) := by
  have hv : V ∈ R.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hR; exact hv
  have e : I1 - (I1 - I2) = I2 := by grind
  -- one operating mode of the device
  have mode : ∀ (dv : Itv) (di : Win) (f : Region → Region), V ∈ dv → I1 - I2 ∈ di →
      (∀ Q : Region, Q.Has V I1 T → (f Q).Has V I2 (T ++ [[V, I1 - I2]])) →
      ∃ R' ∈ ((R.within dv ⟨di.lo, none⟩).tighten.map f).toList, R'.Has V I2 (T ++ [[V, I1 - I2]]) := by
    intro dv di f h1 h2 h3
    obtain ⟨Q, hQ, hQ'⟩ := Region.has_tighten
      (Region.has_within (v := dv) (i := ⟨di.lo, none⟩) hR h1 (from_mem (by have := h2.1; grind)))
    exact ⟨f Q, mem_map_some f hQ, h3 Q hQ'⟩
  have stiff : ∀ (di : Win) (b : Bool), I1 - I2 ∈ di → (b = true → di.lo < I1 - I2) → 0 ≤ I1 - I2 →
      ∀ Q : Region, Q.Has V I1 T →
      (Region.stiff Q.v (Q.i.sub di) (Q.clampProbes di b)).Has V I2 (T ++ [[V, I1 - I2]]) := by
    intro di b hdi hb h0 Q hQ
    have hp := has_clampProbes hQ hdi hb h0 hI
    obtain ⟨_, _, _, _, _, _, hv, hi, -⟩ := hQ
    exact Region.has_stiff hv (by have := Win.mem_sub hi hdi (by grind); rwa [e] at this) hV hI hp
  simp only [Diode.law] at h
  simp only [Region.viaDiodeP, List.mem_append]
  rcases h with h | h | h | h
  · have hdi : I1 - I2 ∈ d.boxOff.2 := ofItv_mem' h.2.2.1 h.2.2.2
    obtain ⟨R', h1, h2⟩ := mode d.boxOff.1 d.boxOff.2 (fun Q =>
        ⟨Q.e.add (Q.z.mul ⟨0, d.leak⟩).neg, Q.z, Q.v, Q.i.sub d.boxOff.2, Q.clampProbes d.boxOff.2 false⟩)
      ⟨h.1, h.2.1⟩ hdi (by
        intro Q hQ
        have hp := has_clampProbes (b := false) hQ hdi (by simp) h.2.2.1 hI
        obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, hs, h0, h1⟩ := hQ
        exact ⟨E + -(Z * (I1 - I2)), Z, mem_add hE (mem_neg (mem_mul hZ ⟨h.2.2.1, h.2.2.2⟩)), hZ,
          hZ0, by grind, hv, by have := Win.mem_sub hi hdi (by grind); rwa [e] at this, hp, hV, hI⟩)
    exact ⟨R', .inl (.inl h1), h2⟩
  · have hdi : I1 - I2 ∈ d.boxOn.2 := ofItv_mem' h.2.2.1 h.2.2.2
    obtain ⟨R', h1, h2⟩ := mode d.boxOn.1 d.boxOn.2 _ ⟨h.1, h.2.1⟩ hdi
      (stiff _ false hdi (by simp) (Rat.le_trans hd.2.2.1 h.2.2.1))
    exact ⟨R', .inl (.inr h1), h2⟩
  · have hdi : I1 - I2 ∈ (⟨d.imax, none⟩ : Win) := from_mem (by grind)
    obtain ⟨R', h1, h2⟩ := mode ⟨0, R.v.hi⟩ ⟨d.imax, none⟩ _ ⟨h.1, hv.2⟩ hdi
      (stiff _ true hdi (fun _ => h.2) (by have := hd.2.2; grind))
    exact ⟨R', .inr h1, h2⟩
  · grind

/-- Probes behind a follower whose base current is not tied to its emitter current. -/
theorem has_emitterProbes {Q : Region} {V1 I1 V2 I2 ic vce : Rat} {T : Trace} (h : Q.Has V1 I1 T)
    {vbe : Itv} {pv pc pe : Probe} (hvbe : V1 - V2 ∈ vbe) (h0 : 0 ≤ V1 - V2) (hv : pv.Has V2 I2 vce)
    (hc : pc.Has V2 I2 ic) (he : pe.Has V2 I2 I2) :
    Fits V2 I2 (Q.emitterProbes vbe pv pc pe) (T ++ [[V1 - V2, I1, vce, ic, I2]]) := by
  have hw := h
  obtain ⟨_, _, _, _, _, _, _, hi, -, _, h1⟩ := h
  exact All2.snoc ⟨Probe.has_win (Win.mem_ofItv hvbe) h0, Probe.has_win hi h1, hv, hc, he, trivial⟩
    (Region.fits_mapProbes hw fun p q h => Probe.has_freeze h)

theorem has_icProbe {Q : Region} {V1 I1 V2 I2 ic : Rat} {T : Trace} (h : Q.Has V1 I1 T)
    (e : I2 = I1 + ic) (h0 : 0 ≤ ic) : Q.icProbe.Has V2 I2 ic := by
  obtain ⟨_, _, _, _, _, _, _, hi, -⟩ := h
  refine ⟨⟨h0, by simp [Region.icProbe]⟩, by simp [Region.icProbe], fun x hx => ?_, h0⟩
  simp only [Region.icProbe, Option.map_eq_some_iff] at hx
  obtain ⟨m, hm, rfl⟩ := hx
  exact ⟨1, 0, -I1, mem_pt _, mem_pt _, mem_neg (I := ⟨Q.i.lo, m⟩) ⟨hi.1, hi.2 m hm⟩, by grind⟩

/-- The fraction of the emitter current that enters at the base. -/
theorem base_share {ib ic bm bM : Rat} (hb0 : 0 ≤ bm) (hbM : bm ≤ bM) (hib : 0 ≤ ib)
    (h1 : bm * ib ≤ ic) (h2 : ic ≤ bM * ib) :
    ∃ t, t ∈ (⟨1 / (1 + bM), 1 / (1 + bm)⟩ : Itv) ∧ ib = t * (ib + ic) := by
  by_cases e : ib = 0
  · subst e
    exact ⟨1 / (1 + bm), ⟨Itv.div_le_div (by grind) (by grind) (by grind), Rat.le_refl⟩, by grind⟩
  · have hm := Rat.mul_nonneg hb0 hib
    have hs : 0 < ib + ic := by grind
    exact ⟨ib / (ib + ic), ⟨Itv.div_le_div (by grind) hs (by grind),
      Itv.div_le_div hs (by grind) (by grind)⟩, by grind⟩

theorem regions_follower {q : Bjt} (hq : q.Valid) {vc : Itv} {R : Region}
    {V1 I1 V2 I2 ic vcc : Rat} {T : Trace}
    (hvc : vcc ∈ vc) (hside : R.v.hi ≤ vc.lo) (hR : R.Has V1 I1 T)
    (h : q.law (V1 - V2) I1 (vcc - V2) ic) (hI2 : I2 = I1 + ic) (hV : 0 ≤ V2) (hI : 0 ≤ I2) :
    ∃ R' ∈ R.viaFollower vc q, R'.Has V2 I2 (T ++ [[V1 - V2, I1, vcc - V2, ic, I2]]) := by
  have hv : V1 ∈ R.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hR; exact hv
  have hI1 : 0 ≤ I1 := by obtain ⟨_, _, -, -, -, -, -, -, -, -, h⟩ := hR; exact h
  have mode : ∀ (i : Win) (f : Region → Region), I1 ∈ i →
      (∀ Q : Region, Q.Has V1 I1 T → (f Q).Has V2 I2 (T ++ [[V1 - V2, I1, vcc - V2, ic, I2]])) →
      ∃ R' ∈ ((R.within R.v i).tighten.map f).toList,
        R'.Has V2 I2 (T ++ [[V1 - V2, I1, vcc - V2, ic, I2]]) := by
    intro i f h1 h3
    obtain ⟨Q, hQ, hQ'⟩ := Region.has_tighten (Region.has_within (v := R.v) (i := i) hR hv h1)
    exact ⟨f Q, mem_map_some f hQ, h3 Q hQ'⟩
  simp only [Bjt.Valid] at hq
  have hbb : q.betaMin * I1 ≤ q.betaMax * I1 := Rat.mul_le_mul_of_nonneg_right hq.2.2.2.1 hI1
  have hb0 : 0 ≤ q.betaMin * I1 := Rat.mul_nonneg hq.2.2.1 hI1
  have vce : 0 ≤ vcc - V2 → (Probe.form (.pt 0) (.pt (-1)) vc).Has V2 I2 (vcc - V2) := fun h0 =>
    has_below hvc ⟨h0, by simp⟩ (by simp) h0
  have ie : (Probe.form (.pt 1) (.pt 0) (.pt 0)).Has V2 I2 I2 := has_current ⟨hI, by simp⟩ (by simp) hI
  simp only [Bjt.law] at h
  simp only [Region.viaFollower, List.mem_append]
  rcases h with h | h | h | h | h | h
  · obtain ⟨R', a, b⟩ := mode (.ofItv ⟨0, q.leak⟩) _ (ofItv_mem' h.2.2.1 h.2.2.2.1) (by
        intro Q hQ
        have ps := has_emitterProbes hQ (vbe := ⟨0, q.vbeMax⟩) (pc := { w := .ofItv ⟨0, q.leakC⟩ })
          ⟨h.1, h.2.1⟩ h.1 (vce h.2.2.2.2.2.2)
          (Probe.has_win (ofItv_mem' h.2.2.2.2.1 h.2.2.2.2.2.1) h.2.2.2.2.1) ie
        obtain ⟨_, _, _, _, _, _, hv, hi, -⟩ := hQ
        rw [mem_def] at hv
        exact Region.has_stiff (v := ⟨Q.v.lo - q.vbeMax, Q.v.hi⟩) (i := .ofItv ⟨0, q.leak + q.leakC⟩)
          ⟨by simp only; grind, by simp only; grind⟩ (ofItv_mem' hI (by grind)) hV hI ps)
    exact ⟨R', .inl (.inl (.inl (.inl a))), b⟩
  · obtain ⟨R', a, b⟩ := mode ⟨q.leak, none⟩ (fun Q =>
        ⟨Q.e.add ⟨-q.vbeMax, -q.vbeMin⟩, ⟨rmax 0 Q.z.lo / (1 + q.betaMax), Q.z.hi / (1 + q.betaMin)⟩,
          ⟨Q.v.lo - q.vbeMax, rmin (Q.v.hi - q.vbeMin) (vc.hi - q.vceSat)⟩,
          ⟨rmax 0 Q.i.lo * (1 + q.betaMin), Q.i.hi.map (· * (1 + q.betaMax))⟩,
          Q.mapProbes (·.drop ⟨1 / (1 + q.betaMax), 1 / (1 + q.betaMin)⟩ (.pt 0) ⟨q.vbeMin, q.vbeMax⟩) ++
            [[{ w := .ofItv ⟨q.vbeMin, q.vbeMax⟩ },
              ⟨Q.i, false, some ⟨⟨1 / (1 + q.betaMax), 1 / (1 + q.betaMin)⟩, .pt 0, .pt 0⟩⟩,
              .form (.pt 0) (.pt (-1)) vc,
              .form (Itv.add (.pt 1) (Itv.neg ⟨1 / (1 + q.betaMax), 1 / (1 + q.betaMin)⟩)) (.pt 0) (.pt 0),
              .form (.pt 1) (.pt 0) (.pt 0)]]⟩)
      (from_mem h.2.2.1) (by
        intro Q hw
        obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, -, h0, h1⟩ := id hw
        obtain ⟨Z', hZ', hZ0', hz⟩ := emitter_resistance hZ hZ0 hq.2.2.1 hq.2.2.2.1 hI1
          h.2.2.2.1 h.2.2.2.2.1
        obtain ⟨t, ht, hte⟩ := base_share hq.2.2.1 hq.2.2.2.1 hI1 h.2.2.2.1 h.2.2.2.2.1
        rw [← hI2] at hte
        have hbe : V1 - V2 ∈ (⟨q.vbeMin, q.vbeMax⟩ : Itv) := ⟨h.1, h.2.1⟩
        have hic : 0 ≤ ic := by grind
        refine ⟨E + -(V1 - V2), Z', mem_add hE ?_, hZ', hZ0', by rw [hI2, hz]; grind, ?_, ?_,
          All2.snoc ⟨Probe.has_win (Win.mem_ofItv hbe) (by grind),
            ⟨hi, by simp, fun x hx => by
              cases hx; exact ⟨t, 0, 0, ht, mem_pt 0, mem_pt 0, by grind⟩, h1⟩,
            vce (by grind), Probe.has_form (1 + -t) 0 0 (mem_add (mem_pt 1) (mem_neg ht)) (mem_pt 0)
              (mem_pt 0) (by grind) hic, ie, trivial⟩
            (Region.fits_mapProbes hw fun p x h => Probe.has_drop h ht (mem_pt 0) hbe hte (by grind)), hV, hI⟩
        · rw [mem_def]; constructor <;> simp only <;> grind
        · rw [mem_def] at hv hvc ⊢
          constructor
          · simp only; grind
          · simp only [rmin]; grind
        · constructor
          · have a : rmax 0 Q.i.lo ≤ I1 := by have := hi.1; simp only [rmax]; grind
            have b := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1 + q.betaMin by grind)
            simp only; grind
          · intro k hk
            simp only [Option.map_eq_some_iff] at hk
            obtain ⟨m, hm, rfl⟩ := hk
            have b := Rat.mul_le_mul_of_nonneg_right (hi.2 m hm) (show 0 ≤ 1 + q.betaMax by grind)
            grind)
    exact ⟨R', .inl (.inl (.inl (.inr a))), b⟩
  · obtain ⟨R', a, b⟩ := mode ⟨q.leak, none⟩ _ (from_mem h.2.2.1) (by
        intro Q hQ
        have ps := has_emitterProbes hQ (vbe := ⟨q.vbeMin, q.vbeMax⟩) ⟨h.1, h.2.1⟩ (by grind)
          (vce h.2.2.2.2.2.1) (has_icProbe hQ hI2 h.2.2.2.1) ie
        obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, -⟩ := hQ
        refine Region.has_stiff (v := ⟨rmax (Q.v.lo - q.vbeMax) (vc.lo - q.vceSat), Q.v.hi - q.vbeMin⟩)
          (i := ⟨rmax 0 Q.i.lo, Q.i.hi.map (· * (1 + q.betaMax))⟩) ?_ ?_ hV hI ps
        · rw [mem_def] at hv hvc ⊢
          constructor
          · simp only [rmax]; grind
          · simp only; grind
        · constructor
          · have := hi.1; simp only [rmax]; grind
          · intro k hk
            simp only [Option.map_eq_some_iff] at hk
            obtain ⟨m, hm, rfl⟩ := hk
            have b := Rat.mul_le_mul_of_nonneg_right (hi.2 m hm) (show 0 ≤ 1 + q.betaMax by grind)
            grind)
    exact ⟨R', .inl (.inl (.inr a)), b⟩
  · -- beyond its rating
    rcases h.1 with hr | hr
    · obtain ⟨R', a, b⟩ := mode ⟨0, none⟩ _ (from_mem hI1) (by
          intro Q hQ
          have hv : V1 ∈ Q.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hQ; exact hv
          have ps := has_emitterProbes hQ (vbe := ⟨0, Q.v.hi⟩)
            (pe := ⟨⟨q.ieMax, none⟩, true, some ⟨.pt 1, .pt 0, .pt 0⟩⟩)
            ⟨h.2.1, by have := hv.2; grind⟩ h.2.1 (vce h.2.2.2.2) (has_icProbe hQ hI2 h.2.2.2.1)
            (has_current (from_mem (by grind)) (fun _ => by simp only; grind) hI)
          exact Region.has_stiff (v := ⟨0, Q.v.hi⟩) (i := ⟨q.ieMax, none⟩)
            ⟨hV, by have := hv.2; simp only; grind⟩ (from_mem (by grind)) hV hI ps)
      exact ⟨R', .inl (.inr a), b⟩
    · obtain ⟨R', a, b⟩ := mode ⟨0, none⟩ _ (from_mem hI1) (by
          intro Q hQ
          have hv : V1 ∈ Q.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hQ; exact hv
          have ps := has_emitterProbes hQ (vbe := ⟨0, Q.v.hi⟩)
            (pv := ⟨⟨q.vceMax, none⟩, true, some ⟨.pt 0, .pt (-1), vc⟩⟩)
            ⟨h.2.1, by have := hv.2; grind⟩ h.2.1
            (has_below hvc (from_mem (by grind)) (fun _ => hr) h.2.2.2.2) (has_icProbe hQ hI2 h.2.2.2.1) ie
          exact Region.has_stiff (v := ⟨0, rmin Q.v.hi (vc.hi - q.vceMax)⟩) (i := ⟨0, none⟩)
            ⟨hV, by have := hv.2; have := hvc.2; simp only [rmin]; grind⟩ (from_mem hI) hV hI ps)
      exact ⟨R', .inr a, b⟩
  · grind
  · rw [mem_def] at hv hvc; grind

/-- Current into a switch below a resistor to the supply. -/
theorem switchForm_rel {vc rc K : Itv} {vcc r V I i k : Rat} (hrc : 0 < rc.lo) (hvc : vcc ∈ vc)
    (hr : r ∈ rc) (hk : k ∈ K) (e : vcc - V = r * (i + I)) : (switchForm vc rc K).Rel V I (i + k) := by
  have h1 := mem_recip hrc hr
  have : r ≠ 0 := by have := hr.1; grind
  exact ⟨-1, -(1 / r), vcc * (1 / r) + k, mem_pt _, mem_neg h1, mem_add (mem_mul hvc h1) hk, by grind⟩

theorem has_pullupProbes {vc rc : Itv} {vcc r V I i : Rat} (hrc : 0 < rc.lo) (hvc : vcc ∈ vc)
    (hr : r ∈ rc) (e : vcc - V = r * (i + I)) (h0 : 0 ≤ i + I) :
    All2 (fun p q => Probe.Has p V I q) (pullupProbes vc rc) [vcc - V, i + I] := by
  have h1 := mem_recip hrc hr
  have : r ≠ 0 := by have := hr.1; grind
  have hv : 0 ≤ vcc - V := by rw [e]; exact Rat.mul_nonneg (by have := hr.1; grind) h0
  exact ⟨has_below hvc ⟨hv, by simp⟩ (by simp) hv, Probe.has_form 0 (-(1 / r)) (vcc * (1 / r)) (mem_pt 0)
    (mem_neg h1) (mem_mul hvc h1) (by grind) h0, trivial⟩

theorem mem_switchPower {vc r v : Itv} {vcc V x R I : Rat} (hr0 : 0 < r.lo) (hvc : vcc ≤ vc.hi)
    (hR : R ∈ r) (hv : V ∈ v) (hV : 0 ≤ V) (hx : 0 ≤ x) (hI : 0 ≤ I) (e : vcc - V = R * (x + I)) :
    V * x ∈ switchPower vc.hi r v := by
  rw [mem_def] at hR hv
  refine ⟨Rat.mul_nonneg hV hx, fun h hh => ?_⟩
  simp only [switchPower, Option.some.injEq] at hh
  subst hh
  apply le_div_of hr0
  -- r.lo V x ≤ V (R x) ≤ V (s - V), with `s` the supply
  generalize vc.hi = s at hvc ⊢
  have a := Rat.mul_le_mul_of_nonneg_right hR.1 (Rat.mul_nonneg hV hx)
  have b := Rat.mul_nonneg (a := R) (b := I) (by grind) hI
  have c := Rat.mul_le_mul_of_nonneg_left (show R * x ≤ s - V by grind) hV
  have d : V * x * r.lo ≤ V * (s - V) := by grind
  refine Rat.le_trans d ?_
  split
  · have := Rat.mul_nonneg (a := v.hi - V) (b := s - v.hi - V) (by grind) (by grind); grind
  · split
    · have := Rat.mul_nonneg (a := V - v.lo) (b := V + v.lo - s) (by grind) (by grind); grind
    · have := mul_self_nonneg (V - s / 2); grind

theorem has_switchProbes {Q : Region} {V1 I1 V2 I2 ic vcc r : Rat} {T : Trace} (h : Q.Has V1 I1 T)
    {vc rc v vbe : Itv} {wc we wv : Win} {over high : Bool} (hrc : 0 < rc.lo) (hvc : vcc ∈ vc)
    (hr : r ∈ rc) (e : vcc - V2 = r * (ic + I2)) (hV : 0 ≤ V2) (hI : 0 ≤ I2) (h0 : 0 ≤ ic)
    (hbe : V1 ∈ vbe) (hc : ic ∈ wc) (he : I1 + ic ∈ we) (ho : over = true → we.lo < I1 + ic)
    (hv : V2 ∈ wv) (hh : high = true → wv.lo < V2) (hw : V2 ∈ v) :
    Fits V2 I2 (Q.switchProbes vc rc v vbe wc we over wv high)
      (T ++ [[V1, I1, V2, ic, I1 + ic, V2 * ic, vcc - V2, ic + I2]]) := by
  have hw' := h
  obtain ⟨_, _, _, _, _, _, _, hi, -, hV1, h1⟩ := h
  refine All2.snoc ⟨Probe.has_win (Win.mem_ofItv hbe) hV1, Probe.has_win hi h1, has_port hv hh hV,
    ⟨hc, by simp, fun x hx => ?_, h0⟩, ⟨he, ho, fun x hx => ?_, by grind⟩,
    Probe.has_win (mem_switchPower hrc hvc.2 hr hw hV h0 hI e) (Rat.mul_nonneg hV h0),
    has_pullupProbes hrc hvc hr e (by grind)⟩ (Region.fits_mapProbes hw' fun p q h => Probe.has_freeze h)
  · cases hx
    have := switchForm_rel hrc hvc hr (mem_pt 0) e
    have e0 : ic + 0 = ic := by grind
    rwa [e0] at this
  · simp only [Option.map_eq_some_iff] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have := switchForm_rel hrc hvc hr (K := ⟨Q.i.lo, m⟩) ⟨hi.1, hi.2 m hm⟩ e
    have e0 : ic + I1 = I1 + ic := by grind
    rwa [e0] at this

theorem regions_npn {q : Bjt} (hq : q.Valid) {vc rc : Itv} (hrc : 0 < rc.lo) {R : Region}
    {V1 I1 V2 I2 ic r vcc : Rat} {T : Trace} (hvc' : vcc ∈ vc) (hr' : r ∈ rc) (hR : R.Has V1 I1 T)
    (h : q.law V1 I1 V2 ic) (hI2 : vcc - V2 = r * (ic + I2)) (hV : 0 ≤ V2) (hI : 0 ≤ I2) :
    ∃ R' ∈ R.viaNpn vc q rc, R'.Has V2 I2 (T ++ [[V1, I1, V2, ic, I1 + ic, V2 * ic, vcc - V2, ic + I2]]) := by
  have hv : V1 ∈ R.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hR; exact hv
  have hV1 : 0 ≤ V1 := by obtain ⟨_, _, -, -, -, -, -, -, -, h, -⟩ := hR; exact h
  have hI1 : 0 ≤ I1 := by obtain ⟨_, _, -, -, -, -, -, -, -, -, h⟩ := hR; exact h
  have mode : ∀ (v : Itv) (i : Win) (f : Region → List Region), V1 ∈ v → I1 ∈ i →
      (∀ Q : Region, Q.Has V1 I1 T → ∃ R' ∈ f Q,
        R'.Has V2 I2 (T ++ [[V1, I1, V2, ic, I1 + ic, V2 * ic, vcc - V2, ic + I2]])) →
      ∃ R' ∈ (match (R.within v i).tighten with | some Q => f Q | none => []),
        R'.Has V2 I2 (T ++ [[V1, I1, V2, ic, I1 + ic, V2 * ic, vcc - V2, ic + I2]]) := by
    intro v i f h1 h2 h3
    obtain ⟨Q, hQ, hQ'⟩ := Region.has_tighten (Region.has_within (v := v) (i := i) hR h1 h2)
    rw [hQ]; exact h3 Q hQ'
  have hvc := hvc'
  have hr := hr'
  rw [mem_def] at hvc hr hv
  simp only [Bjt.Valid] at hq
  have hrp : 0 < r := by grind
  simp only [Bjt.law] at h
  have hic : 0 ≤ ic := by
    have hb0 : 0 ≤ q.betaMin * I1 := Rat.mul_nonneg hq.2.2.1 hI1
    grind
  have hvh : 0 ≤ vc.hi := by
    have := Rat.mul_nonneg (a := r) (b := ic + I2) (by grind) (by grind); grind
  have hsum : ic + I2 = (vcc - V2) / r := by have : r ≠ 0 := by grind
                                             grind
  have hmax : ic + I2 ≤ vc.hi / rc.lo := by
    rw [hsum]
    apply Itv.div_le_div hrp hrc
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show vcc - V2 ≤ vc.hi by grind) (by grind))
      (Rat.mul_le_mul_of_nonneg_left hr.1 hvh)
  have hV2 : V2 ≤ vc.hi := by
    have := Rat.mul_nonneg (a := r) (b := ic + I2) (by grind) (by grind); grind
  have hout : I2 ∈ Win.ofItv ⟨0, vc.hi / rc.lo⟩ := ofItv_mem' hI (by grind)
  have any : ∀ x : Rat, 0 ≤ x → x ∈ (⟨0, none⟩ : Win) := fun x h => from_mem h
  -- the output line is `V2 = (vcc - r ic) - r I2`
  have line : ∀ (e v : Itv) (ps : List (List Probe)) {t : Trace}, vcc - r * ic ∈ e → V2 ∈ v →
      Fits V2 I2 ps t → (⟨e, rc, v, .ofItv ⟨0, vc.hi / rc.lo⟩, ps⟩ : Region).Has V2 I2 t := by
    intro e v ps t he hv hs
    exact ⟨vcc - r * ic, r, he, hr', by grind, by grind, hv, hout, hs, hV, hI⟩
  -- the collector takes at most `betaMax` times the base current
  have low : ∀ Q : Region, I1 ∈ Q.i → ic ≤ q.betaMax * I1 →
      (match Q.i.hi with | some h => vc.lo - rc.hi * (q.betaMax * h) | none => 0) ≤ vcc - r * ic := by
    intro Q hi hb
    split
    · rename_i k hk
      have a := Rat.mul_le_mul_of_nonneg_left (hi.2 k hk) (show 0 ≤ q.betaMax by grind)
      have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hb a) (show 0 ≤ r by grind)
      have c := Rat.mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ q.betaMax * k by grind)
      grind
    · have a := Rat.mul_nonneg (a := r) (b := I2) (by grind) hI; grind
  -- probes while the transistor conducts within its rating
  have on : q.vbeMin ≤ V1 → V1 ≤ q.vbeMax → ic ≤ q.betaMax * I1 → ∀ v : Itv, V2 ∈ v → ∀ Q : Region, Q.Has V1 I1 T →
      Fits V2 I2 (Q.switchProbes vc rc v ⟨q.vbeMin, q.vbeMax⟩ ⟨0, Q.i.hi.map (q.betaMax * ·)⟩
        ⟨0, Q.i.hi.map ((1 + q.betaMax) * ·)⟩ false ⟨0, none⟩ false)
        (T ++ [[V1, I1, V2, ic, I1 + ic, V2 * ic, vcc - V2, ic + I2]]) := by
    intro h1 h2 h3 v hw Q hQ
    have hi : I1 ∈ Q.i := by obtain ⟨_, _, -, -, -, -, -, hi, -⟩ := hQ; exact hi
    refine has_switchProbes hQ hrc hvc' hr' hI2 hV hI hic ⟨h1, h2⟩ ⟨hic, fun k hk => ?_⟩
      ⟨by simp only; grind, fun k hk => ?_⟩ (by simp) (any _ hV) (by simp) hw
    · simp only [Option.map_eq_some_iff] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      exact Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_left (hi.2 m hm) (by grind))
    · simp only [Option.map_eq_some_iff] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      have := Rat.mul_le_mul_of_nonneg_left (hi.2 m hm) (show 0 ≤ 1 + q.betaMax by grind)
      grind
  have conducts := fun h1 h2 h3 => mode ⟨q.vbeMin, q.vbeMax⟩ ⟨q.leak, none⟩ (fun Q =>
    let ps (v : Itv) := Q.switchProbes vc rc v ⟨q.vbeMin, q.vbeMax⟩ ⟨0, Q.i.hi.map (q.betaMax * ·)⟩
      ⟨0, Q.i.hi.map ((1 + q.betaMax) * ·)⟩ false ⟨0, none⟩ false
    [⟨⟨match Q.i.hi with | some h => vc.lo - rc.hi * (q.betaMax * h) | none => 0,
        vc.hi - rc.lo * (q.betaMin * rmax 0 Q.i.lo)⟩, rc, ⟨q.vceSat, vc.hi⟩,
        .ofItv ⟨0, vc.hi / rc.lo⟩, ps ⟨q.vceSat, vc.hi⟩⟩,
     ⟨⟨match Q.i.hi with | some h => vc.lo - rc.hi * (q.betaMax * h) | none => 0, vc.hi⟩, rc,
        ⟨0, q.vceSat⟩, .ofItv ⟨0, vc.hi / rc.lo⟩, ps ⟨0, q.vceSat⟩⟩]) ⟨h1, h2⟩ (from_mem h3)
  simp only [Region.viaNpn, List.mem_append]
  rcases h with h | h | h | h | h | h
  · obtain ⟨R', a, b⟩ := mode ⟨0, q.vbeMax⟩ (.ofItv ⟨0, q.leak⟩) _
      ⟨h.1, h.2.1⟩ (ofItv_mem' h.2.2.1 h.2.2.2.1) (by
        intro Q hQ
        have ps := has_switchProbes hQ (vbe := ⟨0, q.vbeMax⟩) (wc := .ofItv ⟨0, q.leakC⟩)
          (over := false) (high := false) hrc hvc' hr' hI2 hV hI hic ⟨h.1, h.2.1⟩
          (ofItv_mem' hic h.2.2.2.2.2.1) (any _ (by grind)) (by simp) (any _ hV) (by simp)
          (v := ⟨0, vc.hi⟩) ⟨hV, hV2⟩
        refine ⟨_, List.mem_singleton.2 rfl,
          line ⟨vc.lo - rc.hi * q.leakC, vc.hi⟩ ⟨0, vc.hi⟩ _ ⟨?_, ?_⟩ ⟨hV, hV2⟩ ps⟩
        · have a := Rat.mul_le_mul_of_nonneg_left h.2.2.2.2.2.1 (show 0 ≤ r by grind)
          have b := Rat.mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ q.leakC by grind)
          simp only; grind
        · have a := Rat.mul_nonneg (a := r) (b := ic) (by grind) hic
          simp only; grind)
    exact ⟨R', .inl (.inl (.inl a)), b⟩
  · obtain ⟨R', a, b⟩ := conducts h.1 h.2.1 h.2.2.1 (by
        intro Q hQ
        have ps := on h.1 h.2.1 h.2.2.2.2.1 ⟨q.vceSat, vc.hi⟩ ⟨h.2.2.2.2.2, hV2⟩ Q hQ
        obtain ⟨_, _, _, _, _, _, _, hi, -⟩ := hQ
        refine ⟨_, List.mem_cons_self .., line _ _ _ ⟨?_, ?_⟩ ⟨h.2.2.2.2.2, hV2⟩ ps⟩
        · exact low Q hi h.2.2.2.2.1
        · have a : rmax 0 Q.i.lo ≤ I1 := by have := hi.1; simp only [rmax]; grind
          have a0 : 0 ≤ rmax 0 Q.i.lo := by simp only [rmax]; grind
          have b := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a hq.2.2.1) h.2.2.2.1
          have c := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ rc.lo by grind)
          have d := Rat.mul_le_mul_of_nonneg_right hr.1 hic
          simp only; grind)
    exact ⟨R', .inl (.inl (.inr a)), b⟩
  · obtain ⟨R', a, b⟩ := conducts h.1 h.2.1 h.2.2.1 (by
        intro Q hQ
        have ps := on h.1 h.2.1 h.2.2.2.2.1 ⟨0, q.vceSat⟩ ⟨hV, h.2.2.2.2.2.2⟩ Q hQ
        obtain ⟨_, _, _, _, _, _, _, hi, -⟩ := hQ
        have a := Rat.mul_nonneg (a := r) (b := ic) (by grind) hic
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), line _ _ _
          ⟨low Q hi h.2.2.2.2.1, by simp only; grind⟩ ⟨hV, h.2.2.2.2.2.2⟩ ps⟩)
    exact ⟨R', .inl (.inl (.inr a)), b⟩
  · -- beyond its rating
    rcases h.1 with hover | hover
    · obtain ⟨R', a, b⟩ := mode ⟨0, R.v.hi⟩ ⟨0, none⟩ (fun Q =>
          let hot : Region := .stiff ⟨0, vc.hi⟩ (.ofItv ⟨0, vc.hi / rc.lo⟩)
            (Q.switchProbes vc rc ⟨0, vc.hi⟩ ⟨0, Q.v.hi⟩ ⟨0, none⟩ ⟨q.ieMax, none⟩ true ⟨0, none⟩ false)
          match Q.i.hi with
          | some h => if h + vc.hi / rc.lo ≤ q.ieMax then [] else [hot]
          | none => [hot]) ⟨hV1, hv.2⟩ (from_mem hI1) (by
          intro Q hQ
          have hvq : V1 ∈ Q.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hQ; exact hv
          have ps := has_switchProbes hQ (vbe := ⟨0, Q.v.hi⟩) (we := ⟨q.ieMax, none⟩) (over := true)
            (high := false) hrc hvc' hr' hI2 hV hI hic ⟨hV1, hvq.2⟩ (any _ hic) (from_mem (by grind))
            (fun _ => hover) (any _ hV) (by simp) (v := ⟨0, vc.hi⟩) ⟨hV, hV2⟩
          have hi : I1 ∈ Q.i := by obtain ⟨_, _, -, -, -, -, -, hi, -⟩ := hQ; exact hi
          have hb := Region.has_stiff (v := ⟨0, vc.hi⟩) ⟨hV, hV2⟩ hout hV hI ps
          dsimp only
          split
          · rename_i k hk
            have := hi.2 k hk
            rw [if_neg (by grind)]
            exact ⟨_, List.mem_singleton.2 rfl, hb⟩
          · exact ⟨_, List.mem_singleton.2 rfl, hb⟩)
      exact ⟨R', .inl (.inr a), b⟩
    · obtain ⟨R', a, b⟩ := mode ⟨0, R.v.hi⟩ ⟨0, none⟩ _ ⟨hV1, hv.2⟩ (from_mem hI1) (by
          intro Q hQ
          have hvq : V1 ∈ Q.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hQ; exact hv
          have ps := has_switchProbes hQ (vbe := ⟨0, Q.v.hi⟩) (wv := ⟨q.vceMax, none⟩) (over := false)
            (high := true) hrc hvc' hr' hI2 hV hI hic ⟨hV1, hvq.2⟩ (any _ hic) (any _ (by grind)) (by simp)
            (from_mem (by grind)) (fun _ => hover) (v := ⟨q.vceMax, vc.hi⟩) ⟨by simp only; grind, hV2⟩
          exact ⟨_, List.mem_singleton.2 rfl, Region.has_stiff (v := ⟨q.vceMax, vc.hi⟩)
            ⟨by simp only; grind, hV2⟩ hout hV hI ps⟩)
      exact ⟨R', .inr a, b⟩
  · grind
  · grind

theorem has_drainProbes {Q : Region} {V1 I1 V2 I2 id vcc r : Rat} {T : Trace} (h : Q.Has V1 I1 T)
    {vc rd v : Itv} {pg pv pi : Probe} (hrd : 0 < rd.lo) (hvc : vcc ∈ vc) (hr : r ∈ rd)
    (e : vcc - V2 = r * (id + I2)) (hV : 0 ≤ V2) (hI : 0 ≤ I2) (h0 : 0 ≤ id)
    (hg : pg.Has V2 I2 V1) (hv : V2 ∈ pv.w ∧ (pv.above = true → pv.w.lo < V2))
    (hd : id ∈ pi.w ∧ (pi.above = true → pi.w.lo < id)) (hw : V2 ∈ v) :
    Fits V2 I2 (Q.drainProbes vc rd v pg pv pi) (T ++ [[V1, V2, id, V2 * id, vcc - V2, id + I2]]) := by
  refine All2.snoc ⟨hg, has_port hv.1 hv.2 hV, ⟨hd.1, hd.2, fun x hx => ?_, h0⟩,
    Probe.has_win (mem_switchPower hrd hvc.2 hr hw hV h0 hI e) (Rat.mul_nonneg hV h0),
    has_pullupProbes hrd hvc hr e (by grind)⟩ (Region.fits_mapProbes h fun p q h => Probe.has_freeze h)
  cases hx
  have := switchForm_rel hrd hvc hr (mem_pt 0) e
  have e0 : id + 0 = id := by grind
  rwa [e0] at this

theorem regions_nmos {m : Mosfet} (hm : m.Valid) {vc rd : Itv} (hrd : 0 < rd.lo) {R : Region}
    {V1 V2 I2 id r vcc : Rat} {T : Trace} (hvc' : vcc ∈ vc) (hr' : r ∈ rd) (hR : R.Has V1 0 T)
    (h : m.law V1 V2 id) (hI2 : vcc - V2 = r * (id + I2)) (hV : 0 ≤ V2) (hI : 0 ≤ I2) :
    ∃ R' ∈ R.viaNmos vc m rd, R'.Has V2 I2 (T ++ [[V1, V2, id, V2 * id, vcc - V2, id + I2]]) := by
  have hv : V1 ∈ R.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hR; exact hv
  have hV1 : 0 ≤ V1 := by obtain ⟨_, _, -, -, -, -, -, -, -, h, -⟩ := hR; exact h
  obtain ⟨Q, hQ, hQ'⟩ := Region.has_tighten (Region.has_within (v := ⟨0, R.v.hi⟩)
    (i := .ofItv ⟨0, 0⟩) hR ⟨hV1, hv.2⟩ (ofItv_mem' Rat.le_refl Rat.le_refl))
  have hq : V1 ∈ Q.v := by obtain ⟨_, _, -, -, -, -, hv, -⟩ := hQ'; exact hv
  have hvc := hvc'
  have hr := hr'
  have hgs : Probe.Has { w := .ofItv Q.v } V2 I2 V1 := Probe.has_win (Win.mem_ofItv hq) hV1
  rw [mem_def] at hvc hr hq
  simp only [Mosfet.Valid] at hm
  have hrp : 0 < r := by grind
  simp only [Mosfet.law] at h
  have hsum : id + I2 = (vcc - V2) / r := by have : r ≠ 0 := by grind
                                             grind
  have hid : 0 ≤ id := by
    rcases h with h | h | h | h | h <;> grind
  have hV2 : V2 ≤ vc.hi := by
    have := Rat.mul_nonneg (a := r) (b := id + I2) (by grind) (by grind); grind
  have hmax : id + I2 ≤ vc.hi / rd.lo := by
    rw [hsum]
    apply Itv.div_le_div hrp hrd
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show vcc - V2 ≤ vc.hi by grind) (by grind))
      (Rat.mul_le_mul_of_nonneg_left hr.1 (by grind))
  have hout : I2 ∈ Win.ofItv ⟨0, vc.hi / rd.lo⟩ := ofItv_mem' hI (by grind)
  have any : ∀ x : Rat, 0 ≤ x → x ∈ (⟨0, none⟩ : Win) ∧ (false = true → (0 : Rat) < x) :=
    fun x h => ⟨from_mem h, by simp⟩
  have ps := fun pg pv pi hg hv hd v hw => has_drainProbes (v := v) (pg := pg) (pv := pv) (pi := pi) hQ' hrd hvc' hr'
    hI2 hV hI hid hg hv hd hw
  have full := fun ps' (h : Fits V2 I2 ps' (T ++ [[V1, V2, id, V2 * id, vcc - V2, id + I2]])) =>
    Region.has_stiff (v := ⟨0, vc.hi⟩) ⟨hV, hV2⟩ hout hV hI h
  unfold Region.viaNmos
  rw [hQ]
  simp only [List.mem_append]
  rcases h with h | h | h | h | h
  · refine ⟨⟨⟨vc.lo - rd.hi * m.leak, vc.hi⟩, rd, ⟨0, vc.hi⟩, .ofItv ⟨0, vc.hi / rd.lo⟩, _⟩,
      .inl (.inl (.inl (.inl (.inl ?_)))),
      vcc - r * id, r, ⟨?_, ?_⟩, hr', by grind, by grind, ⟨hV, hV2⟩, hout,
      ps _ { w := ⟨0, none⟩ } { w := .ofItv ⟨0, m.leak⟩ } hgs (any _ hV)
        ⟨ofItv_mem' hid h.2.2.1, by simp⟩ ⟨0, vc.hi⟩ ⟨hV, hV2⟩, hV, hI⟩
    · rw [if_pos (Rat.le_trans hq.1 h.1)]; exact List.mem_singleton.2 rfl
    · have a := Rat.mul_le_mul_of_nonneg_left h.2.2.1 (show 0 ≤ r by grind)
      have b := Rat.mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ m.leak by grind)
      simp only; grind
    · have a := Rat.mul_nonneg (a := r) (b := id) (by grind) hid
      simp only; grind
  · refine ⟨_, .inl (.inl (.inl (.inl (.inr ?_)))), full _ (ps _ { w := ⟨0, none⟩ } { w := ⟨0, none⟩ } hgs
      (any _ hV) (any _ hid) ⟨0, vc.hi⟩ ⟨hV, hV2⟩)⟩
    rw [if_pos ⟨Rat.le_trans h.1 hq.2, Rat.le_trans hq.1 h.2.1⟩]; exact List.mem_singleton.2 rfl
  · refine ⟨.stiff ⟨0, vc.hi * (m.ron / (m.ron + rd.lo))⟩ (.ofItv ⟨0, vc.hi / rd.lo⟩) _,
      .inl (.inl (.inl (.inr ?_))),
      have hlow : V2 ∈ (⟨0, vc.hi * (m.ron / (m.ron + rd.lo))⟩ : Itv) := ⟨hV, ?_⟩
      Region.has_stiff hlow hout hV hI (ps _ { w := ⟨0, none⟩ } { w := ⟨0, none⟩ } hgs
        (any _ hV) (any _ hid) _ hlow)⟩
    · rw [if_pos (Rat.le_trans h.1 hq.2)]; exact List.mem_singleton.2 rfl
    · -- V2 (ron + r) ≤ ron vcc, and r ≥ rd.lo
      have a := Rat.mul_le_mul_of_nonneg_left h.2.2.2 (show 0 ≤ r by grind)
      have b := Rat.mul_nonneg (a := r) (b := I2) (by grind) hI
      have c := Rat.mul_le_mul_of_nonneg_left (show r * id ≤ vcc - V2 by grind) (show 0 ≤ m.ron by grind)
      have d : V2 * (m.ron + r) ≤ m.ron * vcc := by grind
      have e := Rat.mul_le_mul_of_nonneg_left (show rd.lo ≤ r by grind) hV
      have f := Rat.mul_le_mul_of_nonneg_left hvc.2 (show 0 ≤ m.ron by grind)
      have g : vc.hi * (m.ron / (m.ron + rd.lo)) = vc.hi * m.ron / (m.ron + rd.lo) := by grind
      simp only
      rw [g]
      apply le_div_of (by grind)
      grind
  · -- beyond its rating
    rcases h.1 with h1 | h1 | h1
    · refine ⟨_, .inl (.inl (.inr ?_)),
        full _ (ps _ { w := ⟨0, none⟩ } { w := ⟨m.idMax, none⟩, above := true } hgs (any _ hV)
          ⟨from_mem (by grind), fun _ => h1⟩ ⟨0, vc.hi⟩ ⟨hV, hV2⟩)⟩
      rw [if_pos (by grind)]; exact List.mem_singleton.2 rfl
    · refine ⟨_, .inl (.inr ?_), full _ (ps { w := ⟨m.vgsMax, none⟩, above := true }
        { w := ⟨0, none⟩ } { w := ⟨0, none⟩ }
        ⟨from_mem (by grind), fun _ => h1, by simp, hV1⟩ (any _ hV) (any _ hid) ⟨0, vc.hi⟩ ⟨hV, hV2⟩)⟩
      rw [if_pos (by grind)]; exact List.mem_singleton.2 rfl
    · exact ⟨_, .inr (List.mem_singleton.2 rfl), Region.has_stiff (v := ⟨m.vdsMax, vc.hi⟩)
        ⟨by simp only; grind, hV2⟩ hout hV hI (ps _ { w := ⟨m.vdsMax, none⟩, above := true } { w := ⟨0, none⟩ } hgs ⟨from_mem (by grind), fun _ => h1⟩
          (any _ hid) ⟨m.vdsMax, vc.hi⟩ ⟨by simp only; grind, hV2⟩)⟩
  · have : 0 < id + I2 := by rw [hsum]; exact Itv.div_pos (by grind) hrp
    grind

/-- One more stage: its quantities `q` join the trace. -/
def Stage.step (M : Model Rat) (s : Stage Rat) (P : Reach Trace) : Reach Trace :=
  fun V2 I2 t => ∃ V1 I1 t' q, t = t' ++ [q] ∧ P V1 I1 t' ∧ s.obs M V1 I1 V2 I2 q

/-- One step of region inference is sound. -/
theorem Stage.power_sound {s : Stage Rat} {S : Stage Itv} (h : s.In S) {vc : Itv} {vcc lo : Rat}
    (h0 : 0 ≤ vc.lo) (hvc : vcc ∈ vc) {P : Reach Trace} {T T' : PowerTy} (hT : T.Models P)
    (hp : S.power vc T = some T') : T'.Models (s.step (.dc ⟨lo, vcc⟩) P) := by
  simp only [Stage.power] at hp
  split at hp
  case isFalse => simp at hp
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hS, side⟩ := hc
  simp only [Option.some.injEq] at hp
  subst hp
  have hvc0 : 0 ≤ vcc := Rat.le_trans h0 hvc.1
  constructor
  · rintro V2 I2 _ ⟨V1, I1, t, q, rfl, hp, hd⟩ hV
    exact Stage.den_neg h hS (R := ⟨lo, vcc⟩) hvc0 (hT.neg _ _ _ hp) (Stage.den_iff_obs.2 ⟨q, hd⟩) hV
  rintro V2 I2 _ ⟨V1, I1, t, q, rfl, hp, hd⟩ hV hI
  obtain ⟨hV1, hI1⟩ := Stage.den_back h hS hT side hp (Stage.den_iff_obs.2 ⟨q, hd⟩) hV hI
  obtain ⟨R, hR, hh⟩ := hT.pos _ _ _ hp hV1 hI1
  suffices ∃ R' ∈ S.regions vc R, R'.Has V2 I2 (t ++ [q]) by
    obtain ⟨R', h1, h2⟩ := this
    obtain ⟨Q, hQ, h3⟩ := Region.has_tighten h2
    exact ⟨Q, List.mem_flatMap.2 ⟨R, hR, List.mem_filterMap.2 ⟨R', h1, hQ⟩⟩, h3⟩
  cases s <;> cases S <;> simp only [Stage.Rel] at h <;>
    simp only [Stage.powerB, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at hS <;>
    simp only [Stage.obs, Stage.den, Model.dc, id, Stage.sideB, List.all_eq_true,
      decide_eq_true_eq] at hd side
  case series.series r r' =>
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := hd
    have hw := hh
    obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, -, _, _⟩ := hh
    have hr := h
    rw [mem_def] at hr hv
    have p := Rat.mul_nonneg (a := r) (b := I2) (by grind) hI
    refine ⟨_, List.mem_singleton.2 rfl, E, Z + r, hE, mem_add hZ h, by grind, by grind,
      ⟨hV, ?_⟩, hi, All2.snoc ⟨Probe.has_form (-Z) (-1) E (mem_neg hZ) (mem_pt _) hE (by grind)
        (by grind), has_current ⟨hI, by simp⟩ (by simp) hI, trivial⟩ (Region.fits_mapProbes hw fun p q h =>
          Probe.has_drop h (mem_pt 1) ‹_› (mem_pt 0) (by grind) (by grind)), hV, hI⟩
    simp only
    split
    · rename_i hlo
      have a := Rat.mul_le_mul_of_nonneg_right hr.1 hlo
      have b := Rat.mul_le_mul_of_nonneg_left hi.1 (show 0 ≤ r by grind)
      grind
    · grind
  case shunt.shunt r r' =>
    obtain ⟨⟨rfl, h1⟩, rfl⟩ := hd
    have hw := hh
    obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, -, _, _⟩ := hh
    have hr := h
    have hvv := hv
    rw [mem_def] at hr hvv
    have hrp : 0 < r := by grind
    have hq : I1 - I2 = V2 / r := by have : r ≠ 0 := by grind
                                     grind
    have hq0 := Itv.div_nonneg hV hrp
    have hc : r + Z ≠ 0 := by grind
    have hz : 0 ≤ (⟨rmax 0 R.z.lo, R.z.hi⟩ : Itv).lo := by simp only [rmax]; grind
    have hZ : Z ∈ (⟨rmax 0 R.z.lo, R.z.hi⟩ : Itv) := by simp only [mem_def, rmax] at *; grind
    have hdv : V2 / r ∈ (⟨rmax 0 R.v.lo / r'.hi, R.v.hi / r'.lo⟩ : Itv) := by
      constructor
      · apply Itv.div_le_div (by grind) hrp
        have a : rmax 0 R.v.lo ≤ V2 := by simp only [rmax]; grind
        have a0 : 0 ≤ rmax 0 R.v.lo := by simp only [rmax]; grind
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (by grind))
          (Rat.mul_le_mul_of_nonneg_left hr.2 hV)
      · apply Itv.div_le_div hrp hS
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hvv.2 (by grind))
          (Rat.mul_le_mul_of_nonneg_left hr.1 (by grind))
    have hg := mem_recip hS h
    refine ⟨_, List.mem_singleton.2 rfl, E * (r / (r + Z)), r * Z / (r + Z),
      mem_mul hE (mem_frac hS hz h hZ), mem_par hS hz h hZ,
      Itv.div_nonneg (Rat.mul_nonneg (by grind) hZ0) (by grind), ?_, hv, ?_,
      All2.snoc ⟨has_port ⟨hV, by simp⟩ (by simp) hV,
        Probe.has_form 0 (1 / r) 0 (mem_pt 0) hg (mem_pt 0) (by grind) (by grind), trivial⟩
        (Region.fits_mapProbes hw fun p q h => Probe.has_tap h hg (Win.mem_ofItv (mem_pt 0)) (by grind)), hV, hI⟩
    · have e : V2 * (r + Z) = r * (E - Z * I2) := by
        have : V2 = E - Z * (I2 + V2 / r) := by grind
        have : r * V2 = r * E - Z * (r * I2 + V2) := by grind
        grind
      grind
    · have e : I2 = I1 - V2 / r := by grind
      rw [e]
      exact Win.mem_sub hi (Win.mem_ofItv hdv) (by grind)
  case shuntC.shuntC =>
    obtain ⟨⟨rfl, h1⟩, rfl⟩ := hd
    have : I1 = I2 := by grind
    subst this
    obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, hs, _, _⟩ := hh
    exact ⟨_, List.mem_singleton.2 rfl, E, Z, hE, hZ, hZ0, he, hv, hi,
      All2.snoc ⟨has_port ⟨hV, by simp⟩ (by simp) hV,
        Probe.has_win (Win.mem_ofItv (by rw [show I1 - I1 = 0 by grind]; exact mem_pt 0)) (by grind),
        trivial⟩ hs, hV, hI⟩
  case seriesL.seriesL =>
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := hd
    have : V1 = V2 := by grind
    subst this
    obtain ⟨E, Z, hE, hZ, hZ0, he, hv, hi, hs, _, _⟩ := hh
    exact ⟨_, List.mem_singleton.2 rfl, E, Z, hE, hZ, hZ0, he, hv, hi,
      All2.snoc ⟨Probe.has_win (Win.mem_ofItv (by rw [show V1 - V1 = 0 by grind]; exact mem_pt 0))
        (by grind), has_current ⟨hI, by simp⟩ (by simp) hI, trivial⟩ hs, hV, hI⟩
  case seriesD.seriesD =>
    subst h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := hd
    exact regions_diodeS hS hh h1 hV
  case shuntD.shuntD =>
    subst h
    obtain ⟨⟨rfl, h1⟩, rfl⟩ := hd
    exact regions_diodeP hS hh h1 hV hI
  case follower.follower =>
    subst h
    obtain ⟨ic, h1, rfl, rfl⟩ := hd
    exact regions_follower hS hvc (side R hR) hh h1 rfl hV hI
  case npnInv.npnInv =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨ic, h1, h2, rfl⟩ := hd
    exact regions_npn hS.1 hS.2 hvc h hh h1 h2 hV hI
  case nmosInv.nmosInv =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, id, h1, h2, rfl⟩ := hd
    exact regions_nmos hS.1 hS.2 hvc h hh h1 h2 hV hI

theorem Chain.power_sound {vc : Itv} {vcc lo : Rat} (h0 : 0 ≤ vc.lo) (hvc : vcc ∈ vc) :
    ∀ {c : Chain Rat} {C : Chain Itv}, c.Rel (fun x (I : Itv) => x ∈ I) C → ∀ {P : Reach Trace}
      {T T' : PowerTy}, T.Models P → C.power vc T = some T' →
      T'.Models (fun V2 I2 t => ∃ V1 I1 t1 t2, t = t1 ++ t2 ∧ P V1 I1 t1 ∧
        Chain.obs (.dc ⟨lo, vcc⟩) c V1 I1 V2 I2 t2)
  | [], [], _, P, T, T', hT, hp => by
    simp only [Chain.power, Option.some.injEq] at hp
    subst hp
    constructor
    · rintro V I _ ⟨_, _, t, _, rfl, h, rfl, rfl, rfl⟩; exact hT.neg _ _ t h
    · rintro V I _ ⟨_, _, t, _, rfl, h, rfl, rfl, rfl⟩; rw [List.append_nil]; exact hT.pos _ _ _ h
  | s :: c, S :: C, ⟨h1, h2⟩, P, T, T', hT, hp => by
    simp only [Chain.power] at hp
    split at hp
    · rename_i T1 hT1
      have ih := power_sound (lo := lo) h0 hvc h2 (Stage.power_sound (lo := lo) h1 h0 hvc hT hT1) hp
      have reach : ∀ V I t, (∃ V1 I1 t1 t2, t = t1 ++ t2 ∧ P V1 I1 t1 ∧
          Chain.obs (.dc ⟨lo, vcc⟩) (s :: c) V1 I1 V I t2) → ∃ V1 I1 t1 t2, t = t1 ++ t2 ∧
          s.step (.dc ⟨lo, vcc⟩) P V1 I1 t1 ∧
          Chain.obs (.dc ⟨lo, vcc⟩) c V1 I1 V I t2 := by
        rintro V I _ ⟨V1, I1, t1, _, rfl, hp, Vm, Im, q, t2, rfl, a, b⟩
        exact ⟨Vm, Im, t1 ++ [q], t2, by simp, ⟨V1, I1, t1, q, rfl, hp, a⟩, b⟩
      exact ⟨fun V I t h => ih.neg V I t (reach V I t h), fun V I t h => ih.pos V I t (reach V I t h)⟩
    · simp at hp
  | [], _ :: _, h, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _ => h.elim

end ElectroLean
