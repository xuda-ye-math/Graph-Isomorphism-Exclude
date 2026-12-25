module

public import Isomorphism.First.Caller.Active.Interface
public import GIMachine.First.Labels.Transform
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# The common ambient presentation of recursive label tasks

The whole-group operand in an empty conjunction is computed from the
ambient list. Its identity prefix disappears in compression. This is
the only place where the internal generator list is read separately
from the generator list on the wire.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active

open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Faithful (Numbered)

structure Base where
  G : Type
  [group : Group G]
  d : ℕ
  hd : 1 ≤ d
  p : ℕ
  R : Numbered d p G
  W : Numbered d p G
  same : R.action = W.action
  padding : ∃ j, R.gens = List.replicate j 1 ++ W.gens
  r : Rates
  t : Tables.Input G
  f : Fixed.Replies R r t
  valid : ∀ q : r.Request R t, q.val.Good p (f q)
  N : ℕ
  room : d + d*p + 1 ≤ N

attribute [instance] Base.group

namespace Base

variable (B : Base)

abbrev Request := B.r.Request B.R B.t
abbrev Cmd (α : Type) := Fixed.Cmd B.R B.r B.t α

def header := Codec.nat.put B.p ++ (Codec.permutation B.p).list.put (B.W.gens.map B.W.action)

def showAnswer (a : Answer B.G) :=
  (Faithful.Payload.cosetCodec B.p).option.put (a.map (GeneratorCoset.project B.W.action))

theorem two : 2 ≤ B.N := by have := B.hd; have := B.room; omega

theorem degree : B.p + 1 ≤ B.N := by
  have := Nat.le_mul_of_pos_left B.p B.hd
  have := B.room
  omega

theorem compress (l : List B.G) : Fibers.compress B.R l = Fibers.compress B.W l := by
  have eq : Fibers.member B.R = Fibers.member B.W := by
    funext xs g
    exact Bool.eq_iff_iff.mpr ((Fibers.member_spec B.R xs g).trans
      (Fibers.member_spec B.W xs g).symm)
  rw [Fibers.compress,Fibers.compress,eq]

theorem shrink_eq (a : Answer B.G) : shrink B.R a = shrink B.W a := by
  simp only [shrink,B.compress]

theorem initial : Orbit.start B.R = Orbit.start B.W := by
  have empty (j : ℕ) : Fibers.compress B.W (List.replicate j 1 ++ B.W.gens) =
      Fibers.compress B.W B.W.gens := by
    unfold Fibers.compress
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ,List.cons_append,compressWith,ih,
        ite_eq_left ((Fibers.member_spec B.W _ 1).mpr (Subgroup.one_mem _))]
  obtain ⟨j,e⟩ := B.padding
  simp only [Orbit.start,Tables.Input.whole,shrink,Option.map_some,B.compress,e,empty]

theorem reply_length {k : ℕ} {q : B.Request} {s t : State} (h : port k B.W B.f q s t) :
    (t.reg 0).length ≤ B.N ^ 7 := by
  rw [h.2.2.2,State.set_here]
  have ht : q.val.problem.q + q.val.problem.q * (B.p + q.val.extra.degree) + 1 ≤ B.N := by
    have hz : q.val.extra.degree = 0 := congrArg (fun z => z.degree) h.1
    exact (Nat.add_le_add_right (Nat.add_le_add q.val.short
      (Nat.mul_le_mul q.val.short (show B.p + q.val.extra.degree ≤ B.p by omega))) 1).trans B.room
  exact Primitive.display_length (q.val.problem.group (addAuxiliary B.W q.val.extra))
    (B.f q) (B.valid q).2 ht B.two

theorem growth {k : ℕ} {s t : State} {n : ℕ} {code : Block} {l : List B.Request}
    (h : Block.Eval (port k B.W B.f) code s t n l) :
    (t.reg 0).length ≤ max (s.reg 0).length (B.N ^ 7) + n := by
  induction h with
  | basic h =>
    exact (Driver.register_length h.within 0).trans (Nat.add_le_add_right (le_max_left _ _) _)
  | call h => exact (B.reply_length h).trans (le_max_right _ _)
  | seq _ _ h g => omega
  | branch _ h => omega
  | stop h => omega
  | step _ _ _ h g => omega

end Base

structure Domain where
  B : Base
  H : Type
  [group : Group H]
  S : Fixed.Scope B.R H

attribute [instance] Domain.group

namespace Domain

variable (D : Domain)

def header := D.B.header ++ (Codec.permutation D.B.p).list.put (D.S.base.gens.map D.S.base.action)

def wire (a : Answer D.H) := answer D.S a

theorem wire_size {a : Answer D.H} (ha : Compact D.B.p a) :
    (D.wire a).length ≤ D.B.N ^ 7 :=
  Primitive.display_length D.S.base a ha D.B.degree D.B.two

theorem wire_send (a : Answer D.H) :
    D.B.showAnswer (D.S.send a) = D.wire a := by
  rw [Base.showAnswer,← D.B.same,Fixed.Scope.send]
  cases a with
  | none => rfl
  | some z =>
    simp only [wire,answer,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl

end Domain

end GI.Graph.FirstPlans.Frame.Layers.Active
