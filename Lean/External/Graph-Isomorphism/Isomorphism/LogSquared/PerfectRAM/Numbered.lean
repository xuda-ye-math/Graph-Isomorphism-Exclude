module

public import Isomorphism.LogSquared.PerfectRAM.Permutation

@[expose] public section

/-! # The ordered generators on the shortened stabilizer image -/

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


open GI.LogSquared.Affine (Marker)
namespace Source
variable (u : Source) (main : GI.CFSG) (a : u.Orbit)

abbrev imageGroup := Marker.stabilizerImage u.s.gamma a (u.choice main a)
abbrev quotient := Marker.project u.s.gamma a (u.choice main a)
abbrev numbered := Marker.numbered u.s.gamma a (u.choice main a)
abbrev lifted := Marker.lifts u.s.gamma a (u.choice main a)
abbrev frame := Marker.frame u.s.gamma a (u.choice main a) u.task.leaf.simple u.hn
abbrev equation (b : u.Orbit) := Marker.job u.s.gamma a (u.choice main a) u.task.leaf.simple u.hn b

theorem numbered_eq :
    (u.numbered main a).gens.map (u.numbered main a).action =
      compressGenerators ((u.gens a).map (u.perm main a)) := by
  dsimp only [numbered,Marker.numbered]
  rw [Atom.Grow.reduce_map _ _ (u.imageGroup main a).subtype_injective,List.map_map]
  rfl

end Source

open GI.LogSquared.Affine (Marker)
namespace Fields
variable {u : α → Source} (h : Fields Γ u) (main : GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (u i).s.x.d).P))
    (hd : Num Γ (fun i => (u i).s.x.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include h hp hd ha

theorem projected :
    PermList Γ (fun i => ((u i).gens (a i)).map ((u i).perm main (a i))) := by
  let l := fun i => (u i).gens (a i)
  let d := fun i => (l i).length
  have gens := h.generators a ha
  have hn := Atom.Probe.count (l := l) (f := fun i => (u i).embed (a i)) gens
  have hg := Atom.Probe.entries (l := l) (f := fun i => (u i).embed (a i)) gens h.seed.degree
  let h' := h.pull (Δ := Γ.bindFin d) Sigma.fst some (fun _ _ => rfl)
  exact Atom.Probe.mapTables (l := l) (fun i => (u i).perm main (a i)) hn
    (h'.perm main (hp.liftFin d) (hd.liftFin d) (fun t => a t.1) (ha.liftFin d)
      (fun t => (l t.1).get t.2) hg)

theorem numbered : PermList Γ (fun i =>
    ((u i).numbered main (a i)).gens.map ((u i).numbered main (a i)).action) := by
  apply Word.congr ((h.projected main hp hd a ha).compressed (h.degree main hp hd a ha))
  intro i
  exact congrArg (Codec.permutation _).list.put ((u i).numbered_eq main (a i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
