module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Prefix
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Fields
public import GIMachine.Quartic.Affine.Seed.Input

@[expose] public section

/-!
# Reading an active perfect packet

The branch and interval witnesses select a semantic problem. The physical
program reads only the untagged packet. The recovered lists and the common
suffix are the inputs to the seed and ambient action computations.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Source where
  s : Principal.Source
  w : s.task.leaf.job.Seed
  hn : ¬ GI.Vector.Affine.Principal s.N.action s.task.leaf.job.f
  selected : s.q.request.branch = .active (.perfect w hn) s.active

namespace Source

variable (u : Source)

abbrev N := u.s.N
abbrev task := u.s.task

def input := activeWord u.s.a.j.measure u.s.q (.perfect u.w u.hn)

theorem input_eq : u.input =
    prefixWord (u.w.lower.gens.map (Jobs.cover u.N)) (u.w.upper.gens.map (Jobs.cover u.N))
      (Jobs.cover u.N u.w.seed) u.s.body := by
  simp only [input, activeWord, Jobs.shapeWord, List.tail_cons, prefixWord, Principal.Source.body,
    List.append_assoc]

end Source

variable {α : Type}

structure Fields (Γ : Formula.Context α) (u : α → Source) : Prop where
  basic : Principal.Fields Γ (fun i => (u i).s)
  seed : Affine.Seed.Input Γ (M := fun i => (u i).N) (fun i => Jobs.cover (u i).N)
    (fun i => (u i).task.leaf.job) (fun i => (u i).w)

namespace Fields

variable {Γ : Formula.Context α} {u : α → Source}

theorem read (h : Word Γ (fun i => (u i).input)) : Fields Γ u := by
  obtain ⟨n,l,r,z,t⟩ := read_prefix
    (fun i => (u i).w.lower.gens.map (Jobs.cover (u i).N))
    (fun i => (u i).w.upper.gens.map (Jobs.cover (u i).N))
    (fun i => Jobs.cover (u i).N (u i).w.seed) (fun i => (u i).s.body)
    (h.congr (fun i => (u i).input_eq))
  have b : Principal.Fields Γ (fun i => (u i).s) := Principal.Fields.read t
  exact ⟨b,fun i => ⟨(u i).s.view⟩,n,b.leaf.perms,l,r,z⟩

theorem pull (h : Fields Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Fields Δ (fun z => u (e z)) :=
  ⟨h.basic.pull e r he,h.seed.pull e r he⟩

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
