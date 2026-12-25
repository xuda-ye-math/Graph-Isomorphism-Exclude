module

public import Isomorphism.LogSquared.LocalRAM.SweepDiagonal
public import GIReduce.Bound.LogSquared.Selected.Dispatch

@[expose] public section

/-! # The exact paired comparison program with its charged decoding step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Faithful.Linked GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.Quartic.Focus
open GI.RAM.ShortRead.Pullback

variable {G Q H : Type} [Group G] [Group Q] {m s k n : ℕ}
    {x : Sweep.Port} {t : Paired x.d m s k n G Q}

structure Trial (x : Sweep.Port) (t : Paired x.d m s k n G Q) where
  a : ℕ
  room : Sweep.Room x a Q
  width : t.width^3 ≤ room.W
  gamma : GammaHat x.d G
  bound : ∀ j, Nat.card (t.B.fiber j) ≤ a

namespace Trial
variable (r : Trial x t) (u v : Perm n)

def run (ht : t.test = true) : x.Program (Answer G) :=
  letI := t.faithful.decidableEq
  Diagonal.run x.tables r.room.space r.room.packets t r.width r.gamma r.bound ht u v r.room.fee

def branch (decode : Answer G → Answer H) : x.Program (Answer H) :=
  if ht : t.test = true then
    (r.run u v ht).bind fun b => .charge r.room.fee (.done (decode b))
  else .charge r.room.fee (.done none)

universe p q
variable {B : Branch.{p,q,0}} {b : B.Node}
    (go : B.Calls (Wide.reply (F := x.F) (c := x.c) (w := x.w) (u := x.u)) b)
    {a W : ℕ} (V : Capacity x.F x.c x.w x.u x.N a Q) (hn : W^42 ≤ x.N)
    (hw : t.width^3 ≤ W) (hc : GammaHat x.d G) (hr : ∀ i, Nat.card (t.B.fiber i) ≤ a)
    (fee : ℕ) (good : Answer H → Prop) (decode : Answer G → Answer H)
    (reject : t.test ≠ true → good none)
    (sound : ∀ z, values z = t.B.equalizer u v → good (decode z))

theorem dispatched :
    ∃ y : Trial x t,
    (Selected.dispatch go x.tables V hn t hw hc hr u v fee good decode reject sound).body =
      y.branch u v decode := by
  refine ⟨⟨a,⟨W,fee,V,hn⟩,hw,hc,hr⟩,?_⟩
  unfold Selected.dispatch branch
  dsimp only
  split
  · rename_i ht
    erw [dite_eq_left ht]
    rfl
  rename_i ht
  erw [dite_eq_right ht]
  rfl

end Trial

end GI.LogSquared.Wide.Wire.ShortBoards
end
