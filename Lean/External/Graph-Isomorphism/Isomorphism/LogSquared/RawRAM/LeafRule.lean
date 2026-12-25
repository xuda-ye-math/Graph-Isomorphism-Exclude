module

public import Isomorphism.LogSquared.RawRAM.Leaf

@[expose] public section

/-! # Local scripts implement the instruction consumed by the cut recursion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

variable {B : α → Pass.Policy} {extra : α → Bits}

theorem handles (c : Call B) :
    Handles (rule B extra) c.v (extra c.i) c.q c.a c.s := by
  intro pre rem tail split stop
  cases rem with
  | nil =>
    rw [List.append_nil] at split
    subst pre
    exact ⟨c,_,_,_,Served.supplied c.s tail,rfl,rfl⟩
  | cons a rem =>
    rcases a with ⟨q,r⟩
    rw [stop (List.cons_ne_nil _ _),List.append_nil]
    exact ⟨c,_,_,_,split ▸ Served.paused pre q r rem,rfl,rfl⟩

theorem leaves (saved : Word Γ extra) (h : Procedure B extra) : Leaves Γ B := by
  refine ⟨rule B extra,extra,effective h,saved,?_⟩
  intro i u q a s good live
  refine ⟨good,?_⟩
  intro pts
  let c : Call B := ⟨i,site u q,q.task.leaf,a,s,pts,good,live⟩
  exact handles (extra := extra) c

end GI.LogSquared.Feedback.RawPlay
end
