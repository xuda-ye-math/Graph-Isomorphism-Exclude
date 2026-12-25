module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Runtime

@[expose] public section

/-!
# A prefix of two successive calls

A proper prefix of the upper path returns its first unanswered
question immediately. At or beyond the boundary, the upper call
returns its coset followed by exactly the lower call's tape.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


universe u

namespace Runtime

variable {d p s k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {Q : Type u}

theorem partition {pre rem u v : List Q} (e : pre ++ rem = u ++ v) :
    (∃ q l, pre ++ q::l = u ∧ rem = q::(l ++ v)) ∨
      ∃ l, pre = u ++ l ∧ l ++ rem = v := by
  rcases List.append_eq_append_iff.mp e with ⟨l,hu,hr⟩ | ⟨l,hu,hr⟩
  · cases l with
    | nil =>
      simp only [List.append_nil,List.nil_append] at hu hr
      exact .inr ⟨[],by rw [List.append_nil,hu],hr⟩
    | cons q l => exact .inl ⟨q,l,hu.symm,hr⟩
  · exact .inr ⟨l,hu,hr.symm⟩

variable (R : Runtime d s k Q)

theorem tape_append (u v : List Q) (tail : Bits) :
    R.tape (u ++ v) tail = R.tape u (R.tape v tail) := by
  rw [tape,tape,tape,List.flatMap_append,List.append_assoc]

theorem suffix_bound (u : List Q) (tail : Bits) :
    tail.length ≤ (R.tape u tail).length := by
  rw [tape,List.length_append]
  exact Nat.le_add_left _ _

variable (x : Job N) (h : N.Bounds s) (ord : N.points.Nodup)
    (C : N.Cut) (hw : (d+2+Nat.clog 2 s)^k < N.bits)
    (he : N.select (Large.Plan.positive hw) = .inl C)

include h ord he

theorem failed {u : List Q} {a : C.upper.Clipped} (ha : a.data = none)
    (upper : R.Plays (x.quotient C) u a) :
    R.Plays x u N.reject := by
  intro pre rem tail e hr ht
  have start := R.first x ord C hw he (R.tape pre tail) h
  have child := upper pre rem tail e hr ht
  rw [ha] at child
  have time := rank_add C.upper_pos C.lower_pos C.sum_eq
  refine Bounded.pass start rfl child ?_
    (R.input_bound x h _ ht) (by omega)
  cases rem with
  | nil => exact reject _ _ _ _
  | cons => exact wait _ _ _ _ _

variable (b : GeneratorCoset N.G) (hb : b.solutions = (x.quotient C).solutions)

def residual (v t : Bits) : Residual where
  u := ⟨⟨R.request x h ord v,Large.Plan.positive hw⟩,C,he⟩
  b := b
  correct := hb
  tape := t

include hb

theorem second (v t : Bits) (hv : (x.quotient C).Valid b) :
    (rules R.A R.E).down (flagged (enter R.head (wire N x) v)
      (returned (reply C.upper (some b)) t))
      (true :: enter R.head (wire (C.lower.restrict b.generators) (x.checkedResidual C b hv)) t) := by
  let r := R.residual x h ord C hw he b hb v t
  exact ⟨(r.u.z.r.input,returned (true::r.answer) t),rfl,
    (r.u.z.r.input,true::r.answer,t),rfl,r,rfl,rfl⟩

theorem shifted (v t tail : Bits) (a : (C.lower.restrict b.generators).Clipped) :
    (rules R.A R.E).down (flagged (flagged (enter R.head (wire N x) v)
      (returned (reply C.upper (some b)) t))
      (returned (reply (C.lower.restrict b.generators) a.data) tail))
      (false :: returned (reply N (Job.liftClipped C b a).data) tail) := by
  let w : Shift := ⟨R.residual x h ord C hw he b hb v t,a,tail⟩
  exact ⟨(w.r.saved,returned w.lower tail),rfl,w,rfl,rfl⟩

theorem success {u v : List Q} {a : C.upper.Clipped} (ha : a.data = some b)
    (upper : R.Plays (x.quotient C) u a)
    (hv : (x.quotient C).Valid b) {z : (C.lower.restrict b.generators).Clipped}
    (lower : R.Plays (x.checkedResidual C b hv) v z) :
    R.Plays x (u ++ v) (Job.liftClipped C b z) := by
  intro pre rem tail e hr ht
  have time := rank_add C.upper_pos C.lower_pos C.sum_eq
  rcases partition e with ⟨q,l,hu,rfl⟩ | ⟨l,rfl,hl⟩
  · have child := upper pre (q::l) tail hu (fun _ => hr (by simp)) ht
    exact Bounded.pass (R.first x ord C hw he _ h) rfl child (wait _ _ _ _ _)
      (R.input_bound x h _ ht) (by omega)
  rw [tape_append] at ht ⊢
  have hs := (R.suffix_bound u _).trans ht
  have up := upper u [] (R.tape l tail) (List.append_nil _) (fun g => (g rfl).elim) ht
  rw [ha] at up
  have down := lower l rem tail hl hr hs
  refine Bounded.both (R.first x ord C hw he _ h) rfl up
    (R.second x h ord C hw he b hb _ _ hv) rfl down ?_ (R.input_bound x h _ ht) ?_ time
  · cases rem with
    | nil => exact R.shifted x h ord C hw he b hb _ _ _ _
    | cons => exact wait _ _ _ _ _
  · cases rem with
    | nil => exact R.output_bound _ _ ((R.suffix_bound l tail).trans hs)
    | cons => exact down.2

end Runtime

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
