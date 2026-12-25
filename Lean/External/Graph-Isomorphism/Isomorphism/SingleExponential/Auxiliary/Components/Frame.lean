module

public import Isomorphism.SingleExponential.Auxiliary.Components.Table
public import GIReduce.Auxiliary.SingleExponential.Forest.Retain

@[expose] public section

/-!
# Retaining the comparison forest through a movement

The two subgroup inclusions are kept separate. First change to the
current labels and then fix the source row. Only the second frame is
issued, with the translated target and the identity tail.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

structure Part (w : Site) where
  W : Type
  [ring : Ring W]
  [alg : Algebra (ZMod w.j.p) W]
  [finite : Finite W]
  [dec : DecidableEq W]
  raw : Comparison w.j.p w.x.K w.j.X W
  hm : raw.dimension ≤ w.j.dimension
  room : raw.ambient.1 ≤ w.j.dimension^4
  keeps : w.goal ⊆ raw.goal

attribute [instance] Part.ring Part.alg Part.finite Part.dec

variable {w : Site}

namespace Part

variable (a : Part w)

def q : Comparison w.j.p w.x.K w.j.X a.W where
  __ := a.raw
  D := w.j.charged.D.letters
  π := w.j.charged.π.comp w.x.K.subtype
  inj := w.j.charged.D.inj.comp w.x.K.subtype_injective
  gens := w.x.localList
  top := w.x.local_top

abbrev base := w.j.charged.onSubgroup w.x.K a.q.goal (ternary _ _ _ _)
  w.j.charged.M w.j.charged.hM

def frame : Frame history a.base :=
  Frame.retain w.x.K _ (ternary _ _ _ _) _ _ w.x le_rfl w.x.localList w.x.local_top

theorem inherited : w.x.size.Inherited a.frame.size :=
  Frame.inherited w.x.K _ (ternary _ _ _ _) _ _ w.x le_rfl w.x.localList w.x.local_top

end Part

structure Failed (w : Site) extends Part w where
  o : toPart.q.Orbit
  hf : toPart.q.Failed o

structure Round (w : Site) extends Failed w where
  ht : 2 ≤ o.count

namespace Round

variable (a : Round w) (i j : a.o.Index)

abbrev task := a.q.pending a.o a.hf i j a.ht a.hm a.room

abbrev seed := a.toPart.frame

def frame : (a.task i j).Frame :=
  Frame.retain (q := a.toPart.base) (a.o.K i) (a.task i j).e.goal
    (ternary _ _ _ _) _ (a.task i j).delayed.hM a.seed le_top
    (a.task i j).e.gens (a.task i j).e.top

theorem listed : (a.frame i j).l = (a.task i j).e.listed := rfl

theorem inherited : w.x.size.Inherited (a.frame i j).size := by
  have h := Frame.inherited (q := a.toPart.base) (a.o.K i) (a.task i j).e.goal
    (ternary _ _ _ _) _ (a.task i j).delayed.hM a.seed le_top
    (a.task i j).e.gens (a.task i j).e.top
  have e := a.toPart.inherited
  exact ⟨h.same.trans e.same,h.sub.trans e.sub,h.cut.trans e.cut⟩

theorem exact : (a.frame i j).solutions = (a.task i j).e.goal :=
  Frame.retained_solutions (q := a.toPart.base) (a.o.K i) (a.task i j).e.goal
    (ternary _ _ _ _) _ (a.task i j).delayed.hM a.seed le_top
    (a.task i j).e.gens (a.task i j).e.top

abbrev parent := entries.ordinary w.j w.x

def issue (c : ℕ) : (entries.ordinary w.j w.x).Child c (.same a.o.count a.ht) :=
  entries.child (p := a.task i j) w.x (a.frame i j) (a.inherited i j) rfl rfl

theorem space : entries.space (.inr (a.task i j)) ≤ entries.space (.inl w.j) := by
  change w.j.p ≤ w.j.env
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end Round
end GI.RAM.Auxiliary.SingleExponential.Components
