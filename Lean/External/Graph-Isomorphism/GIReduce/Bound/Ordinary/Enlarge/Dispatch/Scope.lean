module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Exit
public import GIReduce.Bound.Ordinary.Enlarge.Small.Accounting

@[expose] public section

/-!
# One scope for S2 row tables and top-only exits

The child bound uses its exact degree and compressed request,
not the number of generators before saturation. The extra
allowance affects the packet size alone.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

def ticketMeasure (a : ℕ) := (Monomial.mk 0 15).substitute (degreePower a)

def exitBits (a : ℕ) := packetPrice.substitute (ticketMeasure a)

def exitWork (a e : ℕ) := (returnPrice e).substitute (ticketMeasure a).asWork

include ord in
theorem child_size (q : s.Ticket w) :
    q.job.measure ≤ (ticketMeasure a).eval (Scales.mk d).P j.measure := by
  let W := (degreePower a).eval (Scales.mk d).P j.measure
  have hw : 2 ≤ W := (by decide : 2 ≤ 16).trans (j.min_measure.trans (measure_le a))
  have hm : F.degree ≤ W := F.degree_le.trans (j.degree_le_measure.trans (measure_le a))
  have hn : F.markCount b ≤ W := mark_le ord
  have hl : F.degree + F.markCount b + 2 ≤ W^3 :=
    Tables.Size.plus hw (Tables.Size.plus hw (Tables.Size.one hm) (Tables.Size.one hn))
      (Tables.Size.one hw)
  rw [ticketMeasure,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact q.size.trans ((Nat.pow_le_pow_left hl 5).trans_eq (pow_mul W 3 5).symm)

include ord in
theorem child_work (hd : 5 ≤ d) (e : ℕ) (q : s.Ticket w) :
    (returnPrice e).eval (Scales.mk d).F q.job.measure ≤
      (exitWork a e).eval (Scales.mk d).F j.measure := by
  rw [exitWork,Monomial.substitute_eval]
  exact Monomial.mono_size _ _ ((s.child_size w ord q).trans
    ((ticketMeasure a).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))

variable {c : Rules} {r : Tables.Rates}

structure Resources (a : ℕ) (r : Tables.Rates) (c : Rules) (j : Internal d) : Prop
    extends Supply a r c j where
  exit : (exitBits a).eval (Scales.mk d).P j.measure ≤
    c.prices.bits.eval (Scales.mk d).P j.measure

def dispatchRules (a : ℕ) (r : Tables.Rates) (work calls : Monomial) (index : ℕ) : Rules :=
  { layerRules a r work calls index with
    prices := ⟨work,calls,(powers a (Matching.bits r)).plus (exitBits a)⟩ }

theorem resources (a : ℕ) (r : Tables.Rates) (work calls : Monomial) (index : ℕ) (j : Internal d) :
    Resources a r (dispatchRules a r work calls index) j := by
  have h := supply a r work calls index j
  have hr := Monomial.plus_eval (powers a (Matching.bits r)) (exitBits a)
    (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  have h1 := (Nat.le_add_right _ _).trans hr
  exact ⟨⟨⟨⟨h.support.bits.trans h1,h.support.degree⟩,
    ⟨h.more.bits.trans h1,h.more.degree⟩,⟨h.further.bits.trans h1,h.further.degree⟩,
    h.reserve_le⟩,h.capacity⟩,(Nat.le_add_left _ _).trans hr⟩

include ord in
theorem child_bits (U : Resources a r c j) (q : s.Ticket w) :
    packetPrice.eval (Scales.mk d).P q.job.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure := by
  apply le_trans _ U.exit
  rw [exitBits,Monomial.substitute_eval]
  exact Monomial.mono_size _ _ (s.child_size w ord q)

end GI.Faithful.Ordinary.Frame.Stage
