module

public import Isomorphism.LogSquared.PerfectRAM.Orbit

@[expose] public section

/-! # One ordered affine seed for both projected jobs and orbit cells -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


namespace Marked
structure Source where
  p : ℕ
  d : ℕ
  m : ℕ
  P : Type
  [prime : Fact p.Prime]
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P d
  act : N.G →* Perm m
  view : Affine.Descent.View N act
  x : GI.Vector.Affine.Job N
  w : x.Seed

attribute [instance] Source.prime Source.finite Source.eqP

structure Fields (Γ : Formula.Context α) (u : α → Source) : Prop where
  seed : Affine.Seed.Input Γ (M := fun i => (u i).N) (fun i => (u i).act)
    (fun i => (u i).x) (fun i => (u i).w)

theorem Fields.pull {u : α → Source} (h : Fields Γ u)
    {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Fields Δ (fun z => u (e z)) :=
  ⟨h.seed.pull e r he⟩

end Marked

def Source.visible (u : Source) : Marked.Source where
  p := _
  d := u.s.x.d
  m := _
  P := _
  N := u.N
  act := Jobs.cover u.N
  view := u.s.view
  x := u.task.leaf.job
  w := u.w

theorem Fields.visible {u : α → Source} (h : Fields Γ u) :
    Marked.Fields Γ (fun i => (u i).visible) := ⟨h.seed⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
