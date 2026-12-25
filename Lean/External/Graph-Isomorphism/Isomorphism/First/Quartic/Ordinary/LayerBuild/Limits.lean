module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Stack
public import Isomorphism.First.Quartic.First.Linear.Jobs.Response

@[expose] public section

/-!
# Size of one saved continuation

A returned question can be larger than an ordinary clipped answer.
The uniform polynomial for one transition pays for that case once,
and the same question is relayed verbatim through its ancestors.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


def packetCap (d s : ℕ) := (2+d+s^6+s^12)^16

def answerCap (m : ℕ) := 1 + (Payload.listBound m + Payload.permBound m)

def baseCap (d s m h t : ℕ) := 2*(h+packetCap d s+answerCap m)+t+3

def allowance (A b n : ℕ) := n + A*(n+1)^b

def room (l : ℕ) := 10*(l+1)

def rank (m : ℕ) := 6*(m-1)+1

theorem rank_add {u v m : ℕ} (hu : 0 < u) (hv : 0 < v) (h : v + u = m) :
    rank u + rank v + 5 ≤ rank m := by unfold rank; omega

variable {α : Type} {Γ : Context α} {d s m h t n : α → ℕ}

theorem room_num (A b : ℕ) (hd : Num Γ d) (hs : Num Γ s) (hm : Num Γ m)
    (hh : Num Γ h) (ht : Num Γ t) :
    Num Γ (fun i => room (allowance A b (baseCap (d i) (s i) (m i) (h i) (t i)))) := by
  have one := Num.const Γ 1
  have two := Num.const Γ 2
  have p := First.Cap.fixed_power
    (((two.add hd).add (First.Cap.fixed_power hs 6)).add (First.Cap.fixed_power hs 12)) 16
  have q := (hm.add one).add (hm.mul (hm.add one))
  have sq := First.Cap.fixed_power hm 2
  have r := one.add (((sq.add one).add (sq.mul q)).add q)
  have base := (((two.mul ((hh.add p).add r)).add ht).add (Num.const Γ 3))
  have total := base.add ((Num.const Γ A).mul (First.Cap.fixed_power (base.add one) b))
  exact (Num.const Γ 10).mul (total.add one)

theorem time_num (hs : Num Γ s) :
    Num Γ (fun i => 6*(s i)^6+1) :=
  ((Num.const Γ 6).mul (First.Cap.fixed_power hs 6)).add (Num.const Γ 1)

section

variable {d p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem wire_length (x : Job N) (h : N.Bounds s) : (wire N x).length ≤ packetCap d s := by
  have := h.characteristic
  have := h.degree
  have := h.width
  have := h.gens
  exact packet_bound (n := 2+d+s^6+s^12) (cover N) x (by omega) (by omega) (by omega) (by omega) (by omega)

theorem answer_length (a : N.Clipped) :
    (reply N a.data).length ≤ answerCap (Fintype.card P) :=
  GI.Quartic.Large.Linear.Jobs.response_length _ _ (fun z hz => by
    simpa only [Nat.card_eq_fintype_card,pow_two] using a.short z hz)

theorem enter_length (x : Job N) (h : N.Bounds s) (w v : Bits)
    {t : ℕ} (ht : v.length ≤ t) :
    (enter w (wire N x) v).length ≤ baseCap d s (Fintype.card P) w.length t := by
  have := wire_length x h
  rw [enter,arguments,List.length_cons,pair_length,pair_length,baseCap]
  omega

theorem returned_length (a : N.Clipped) (s h : ℕ) (v : Bits)
    {t : ℕ} (ht : v.length ≤ t) :
    (returned (reply N a.data) v).length ≤ baseCap d s (Fintype.card P) h t := by
  have := answer_length a
  rw [returned,List.length_cons,pair_length,baseCap]
  omega

end

variable {D : Rules} {x y z : Bits} {l i j q : ℕ}

def Bounded (D : Rules) (l : ℕ) (x y : Bits) (q : ℕ) :=
  Trace D (room l) x y q ∧ y.length ≤ l

theorem Bounded.done (step : D.down x (false::y))
    (hx : x.length ≤ l) (hy : y.length ≤ l) (hq : 1 ≤ q) : Bounded D l x y q :=
  ⟨Trace.done step (by unfold room; omega) (by unfold room; omega) hq,hy⟩

theorem Bounded.finalStep {n A b : ℕ}
    (price : ∀ x y n, D.down x y → x.length ≤ n → y.length ≤ A*(n+1)^b)
    (step : D.down x (false::y)) (hx : x.length ≤ n) (hq : 1 ≤ q) :
    Bounded D (allowance A b n) x y q := by
  have := price _ _ n step hx
  rw [List.length_cons] at this
  exact Bounded.done step (by unfold allowance; omega) (by unfold allowance; omega) hq

theorem flagged_length (x y : Bits) : (flagged x y).length ≤ 2*x.length+y.length+3 := by
  rw [flagged,List.length_cons,List.length_cons,pair_length,List.length_tail]
  omega

theorem Bounded.pass {a : Bits}
    (first : D.down x (true::a)) (save : D.up x y (flagged x y))
    (child : Bounded D l a y i) (last : D.down (flagged x y) (false::y))
    (hx : x.length ≤ l) (hq : i+3 ≤ q) : Bounded D l x y q := by
  have := child.2
  have := flagged_length x y
  exact ⟨Trace.branch first save child.1
    (Trace.done last (by unfold room; omega) (by unfold room; omega) le_rfl)
    (by unfold room; omega) hq,child.2⟩

theorem Bounded.both {a c w : Bits}
    (first : D.down x (true::a)) (save : D.up x y (flagged x y))
    (child : Bounded D l a y i) (next : D.down (flagged x y) (true::c))
    (save' : D.up (flagged x y) z (flagged (flagged x y) z))
    (child' : Bounded D l c z j) (last : D.down (flagged (flagged x y) z) (false::w))
    (hx : x.length ≤ l) (hw : w.length ≤ l) (hq : i+j+5 ≤ q) : Bounded D l x w q := by
  have := child.2
  have := child'.2
  have := flagged_length x y
  have := flagged_length (flagged x y) z
  have endStep : Trace D (room l) (flagged (flagged x y) z) w 1 :=
    Trace.done last (by unfold room; omega) (by unfold room; omega) le_rfl
  have after : Trace D (room l) (flagged x y) w (j+1+2) :=
    Trace.branch next save' child'.1 endStep (by unfold room; omega) le_rfl
  exact ⟨Trace.branch first save child.1 after (by unfold room; omega) (by omega),hw⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
