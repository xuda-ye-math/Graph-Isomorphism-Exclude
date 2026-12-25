module

public import Isomorphism.LogSquared.PrincipalRAM.Fields
public import GIMachine.Quartic.Affine.Seed.Input

@[expose] public section

/-! # The visible leaf and decoded seed of a nonprincipal job -/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Source where
  s : ShortPrincipal.Source
  w : s.task.leaf.job.Seed
  hn : ¬ GI.Vector.Affine.Principal s.N.action s.task.leaf.job.f

namespace Source

variable (u : Source)

abbrev N := u.s.N
abbrev task := u.s.task

end Source

variable {α : Type}

structure Fields (Γ : Formula.Context α) (u : α → Source) : Prop where
  basic : ShortPrincipal.Fields Γ (fun i => (u i).s)
  seed : Affine.Seed.Input Γ (M := fun i => (u i).N) (fun i => Jobs.cover (u i).N)
    (fun i => (u i).task.leaf.job) (fun i => (u i).w)

namespace Fields

variable {Γ : Formula.Context α} {u : α → Source}

theorem pull (h : Fields Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Fields Δ (fun z => u (e z)) :=
  ⟨h.basic.pull e r he,h.seed.pull e r he⟩

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
