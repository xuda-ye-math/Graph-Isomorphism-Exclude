module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Permutation

@[expose] public section

/-!
# Reading the ordered permutation image of the local group

The stabilizer generators are evaluated in the disjoint action before
the image list is shortened. Both lists, with their original ordering,
will be used for the forward map and the lift of a returned coset.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

private theorem reduce_image {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (a : w.Orbit s) :
    (w.orbitNumbered s a).gens.map (w.orbitNumbered s a).action =
      compressGenerators ((w.orbitGens s a).map (w.orbitPerm s a)) := by
  dsimp only [GI.Vector.Affine.Job.Seed.orbitNumbered]
  rw [Atom.Grow.reduce_map _ _ (w.OrbitPermImage s a).subtype_injective,List.map_map]
  rfl

namespace Source

variable (u : Source) (a : u.Orbit)

abbrev imageGroup := u.w.OrbitPermImage u.s.gamma a
abbrev quotient := u.w.orbitProject u.s.gamma a
abbrev numbered := u.w.orbitNumbered u.s.gamma a
abbrev lifted := u.w.orbitLifts u.s.gamma a
abbrev frame := u.w.orbitFrame u.s.gamma a u.task.leaf.simple u.hn
abbrev equation (b : u.Orbit) := u.w.orbitJob u.s.gamma a u.task.leaf.simple u.hn b

set_option maxHeartbeats 460000 in
theorem numbered_eq :
    (u.numbered a).gens.map (u.numbered a).action =
      compressGenerators ((u.gens a).map (u.perm a)) := by
  exact reduce_image u.w u.s.gamma a

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include hw ha

set_option maxHeartbeats 620000 in
theorem projected :
    PermList Γ (fun i => ((u i).gens (a i)).map ((u i).perm (a i))) := by
  let l := fun i => (u i).gens (a i)
  let d := fun i => (l i).length
  have hp := h.generators a ha
  have hn := Atom.Probe.count (l := l) (f := fun i => (u i).embed (a i)) hp
  have hg := Atom.Probe.entries (l := l) (f := fun i => (u i).embed (a i)) hp h.seed.degree
  let h' := h.pull (Δ := Γ.bindFin d) Sigma.fst some (fun _ _ => rfl)
  exact Atom.Probe.mapTables (l := l) (fun i => (u i).perm (a i)) hn
    (h'.perm (hw.liftFin d) (fun t => a t.1) (ha.liftFin d)
      (fun t => (l t.1).get t.2) hg)

theorem numbered : PermList Γ (fun i =>
    ((u i).numbered (a i)).gens.map ((u i).numbered (a i)).action) := by
  apply Word.congr ((h.projected hw a ha).compressed (h.degree hw a ha))
  intro i
  exact congrArg (Codec.permutation _).list.put ((u i).numbered_eq (a i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
