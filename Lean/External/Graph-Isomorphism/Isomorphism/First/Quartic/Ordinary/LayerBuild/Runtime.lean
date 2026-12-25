module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Steps
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Limits

@[expose] public section

/-!
# Replay of terminal affine jobs

A request stream is read in chronological order. Once the local job
is complete, the returned frame retains every bit of the unused suffix.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


universe u

variable {d p s k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {Q : Type u}

structure Runtime (d s k : ℕ) (Q : Type u) where
  hd : 5 ≤ d
  A : Family k
  E : Rule
  ask : Q → Bits
  ack : Q → Bits
  caller : Bits
  limit : ℕ
  coeff : ℕ
  power : ℕ
  price : ∀ x y n, (rules A E).down x y → x.length ≤ n →
    y.length ≤ coeff*(n+1)^power

namespace Runtime

variable (R : Runtime d s k Q) (x : Job N) (h : N.Bounds s) (ord : N.points.Nodup)

def head := header d s R.caller

def raw (m : ℕ) := baseCap d s m R.head.length R.limit

def cap (m : ℕ) := allowance R.coeff R.power (R.raw m)

def tape (pre : List Q) (tail : Bits) := pre.flatMap R.ack ++ tail

def event (w tail : Bits) : List Q → Bits
  | [] => returned w tail
  | q::_ => true :: R.ask q

def Plays (l : List Q) (a : N.Clipped) : Prop :=
  ∀ (pre rem : List Q) (tail : Bits), pre ++ rem = l →
    (rem ≠ [] → tail = []) → (R.tape pre tail).length ≤ R.limit →
    Bounded (rules R.A R.E) (R.cap (Fintype.card P))
      (enter R.head (wire N x) (R.tape pre tail))
      (R.event (reply N a.data) tail rem) (rank N.dimension)

def Routes (l : List Q) (a : N.Raw) : Prop :=
  ∀ (pre rem : List Q) (tail : Bits), pre ++ rem = l →
    (rem ≠ [] → tail = []) →
    R.E (arguments R.head (wire N x) (R.tape pre tail)) (R.event (reply N a) tail rem)

def request (t : Bits) : Request where
  d := d
  hd := R.hd
  s := s
  p := p
  P := P
  M := N
  x := x
  h := h
  ordered := ord
  caller := R.caller
  tape := t

include ord in
theorem small (hs : N.bits ≤ (d+2+Nat.clog 2 s)^k) :
    R.Plays x [] (x.fromReply ((R.A d R.hd).run (s^2) x (h.fits hs)).1) := by
  intro pre rem tail e _ ht
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
  let z := R.request x h ord (R.tape [] tail)
  have hz : z.Small k := hs
  refine Bounded.finalStep R.price ?_ (enter_length x h _ _ ht) (by unfold rank; omega)
  refine ⟨z,rfl,?_⟩
  change branch _ _ (decide (z.Small k)::z.input) _
  rw [decide_eq_true hz]
  exact ⟨⟨z,hz⟩,rfl,rfl⟩

include h ord in
theorem simple (hw : (d+2+Nat.clog 2 s)^k < N.bits)
    (hi : N.action.Simple) (he : N.select (Large.Plan.positive hw) = .inr ⟨hi⟩)
    (l : List Q) (a : N.Raw) (ha : x.Good a) (e : R.Routes x l a) :
    R.Plays x l (N.clip a) := by
  intro pre rem tail hp hr ht
  rw [GI.Vector.Affine.Frame.clip_eq a ha.2]
  let z := R.request x h ord (R.tape pre tail)
  have hz : ¬ z.Small k := not_le.mpr hw
  refine Bounded.finalStep R.price ?_ (enter_length x h _ _ ht) (by unfold rank; omega)
  refine ⟨z,rfl,?_⟩
  change branch _ _ (decide (z.Small k)::z.input) _
  rw [decide_eq_false hz]
  refine ⟨⟨z,Large.Plan.positive hw⟩,rfl,?_⟩
  change branch _ _ (flag z.input (decision N (N.select (Large.Plan.positive hw)))) _
  rw [he]
  exact ⟨_,_,rfl,rfl,e pre rem tail hp hr⟩

variable (C : N.Cut) (hw : (d+2+Nat.clog 2 s)^k < N.bits)
  (he : N.select (Large.Plan.positive hw) = .inl C)

include he ord in
theorem first (t : Bits) (hs : N.Bounds s) :
    (rules R.A R.E).down (enter R.head (wire N x) t)
      (true :: enter R.head (wire C.upper (x.quotient C)) t) := by
  let z := R.request x hs ord t
  have hz : ¬ z.Small k := not_le.mpr hw
  refine ⟨z,rfl,?_⟩
  change branch _ _ (decide (z.Small k)::z.input) _
  rw [decide_eq_false hz]
  refine ⟨⟨z,Large.Plan.positive hw⟩,rfl,?_⟩
  change branch _ _ (flag z.input (decision N (N.select (Large.Plan.positive hw)))) _
  rw [he]
  exact ⟨⟨⟨z,Large.Plan.positive hw⟩,C,he⟩,rfl,rfl⟩

theorem wait (x q : Bits) (A : Family k) (E : Rule) (c : Bool) :
    (rules A E).down (flagged (c::x) (true::q)) (false::true::q) := by
  cases c <;> exact ⟨(x,true::q),rfl,(x,q),rfl,rfl⟩

theorem reject (x t : Bits) (A : Family k) (E : Rule) :
    (rules A E).down (flagged (false :: x) (returned [false] t))
      (false :: returned [false] t) :=
  ⟨(x,returned [false] t),rfl,(x,[false],t),rfl,(x,[],t),rfl,rfl⟩

include h in
theorem input_bound (t : Bits) (ht : t.length ≤ R.limit) :
    (enter R.head (wire N x) t).length ≤ R.cap (Fintype.card P) :=
  (enter_length x h _ _ ht).trans (Nat.le_add_right _ _)

theorem output_bound (a : N.Clipped) (tail : Bits) (ht : tail.length ≤ R.limit) :
    (returned (reply N a.data) tail).length ≤ R.cap (Fintype.card P) :=
  (returned_length a s R.head.length _ ht).trans (Nat.le_add_right _ _)

end Runtime

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
