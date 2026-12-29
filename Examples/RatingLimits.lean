import Examples.Ratings
/-! # No quarter-watt resistor survives a jump start -/
namespace Examples
open ElectroLean

/-- `n` asks for the same as `m`, under fewer conditions. -/
def Easier (n m : Mode) : Prop :=
  n.WF ∧ n.vout = m.vout ∧ n.iin = m.iin ∧
  (m.source.lo.si ≤ n.source.lo.si ∧ n.source.hi.si ≤ m.source.hi.si) ∧
  (m.sourceZ.lo.si ≤ n.sourceZ.lo.si ∧ n.sourceZ.hi.si ≤ m.sourceZ.hi.si) ∧
  (m.supply.lo.si ≤ n.supply.lo.si ∧ n.supply.hi.si ≤ m.supply.hi.si) ∧
  (m.load.lo.si ≤ n.load.lo.si ∧ n.load.hi.si ≤ m.load.hi.si)
instance (n m : Mode) : Decidable (Easier n m) := inferInstanceAs (Decidable (_ ∧ _))

theorem easier {c : Circuit} {S T : PowerSpec} (h : PowerMeets c S) (h0 : T.modes ≠ [])
    (hk : T.maxStress = S.maxStress) (hm : ∀ n ∈ T.modes, ∃ m ∈ S.modes, Easier n m) :
    PowerMeets c T where
  modes := h0
  wf n hn := (hm n hn).elim fun _ h => h.2.1
  stress := hk ▸ h.stress
  valid := h.valid
  ok n hn r hr E hE Z hZ vcc hv := by
    obtain ⟨m, hm, _, e1, e2, a, b, d, l⟩ := hm n hn
    have sub : ∀ {x p q p' q' : Rat}, p ≤ p' ∧ q' ≤ q → x ∈ (⟨p', q'⟩ : Itv) → x ∈ (⟨p, q⟩ : Itv) :=
      fun s hx => ⟨Rat.le_trans s.1 hx.1, Rat.le_trans hx.2 s.2⟩
    have k := h.ok m hm r hr E (sub a hE) Z (sub b hZ) vcc (sub d hv)
    rw [hk]
    exact ⟨fun V1 I1 V2 I2 h1 h2 h3 => by rw [e1, e2]; exact k.safe V1 I1 V2 I2 h1 h2 (sub l h3),
      fun V1 I1 V2 I2 u h1 h2 h3 h4 => k.rated V1 I1 V2 I2 u h1 h2 h3 (sub l h4),
      fun I2 hI => k.live I2 (sub l hI)⟩

/-- A car's sensor supply, jump start included. Unlike `carSupply`, it may draw any current. -/
def robust : PowerSpec where
  modes := [
    { name := "run", source := q[9 V .. 15 V], load := q[0 A .. 5 mA], vout := some q[4.5 V .. 5.7 V] },
    { name := "jump start", source := q[20 V .. 24 V], load := q[0 A .. 5 mA],
      vout := some q[4.5 V .. 5.7 V] }]

/-- Two conditions decide it: a weak battery with a full load, and a jump start without load. -/
def decisive : PowerSpec where
  modes := [
    { source := q[9 V .. 9 V], load := q[5 mA .. 5 mA], vout := some q[4.5 V .. 5.7 V] },
    { source := q[24 V .. 24 V], vout := some q[4.5 V .. 5.7 V] }]

/-- Small values burn at 24 V, and large ones starve the load at 9 V. No circuit with at most two
stages, made of quarter-watt resistors and a 5.1 V Zener, does both jobs. -/
theorem quarter_watt_cannot (c : Circuit) (hn : c.length ≤ 2)
    (hc : c.UsesP { shelf with clamps := [.zener5v1] }) : ¬ PowerMeets c robust := fun h =>
  refuteAllPower_sound (S := decisive) (budget := 1000) (by decide +kernel) c hn hc
    (easier h (by decide) rfl (by decide +kernel))

end Examples
