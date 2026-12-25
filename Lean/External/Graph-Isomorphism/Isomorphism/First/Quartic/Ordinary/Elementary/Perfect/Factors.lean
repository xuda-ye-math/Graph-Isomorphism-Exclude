module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Orbit
public import GIMachine.Quartic.Affine.Height.Enumerate.Forward

@[expose] public section

/-!
# Both ordered generator lists of a lifted simple factor

A factor is a conjugate of the first lifted section. All group
elements are still represented in the original faithful leaf action,
including the denominator elements embedded into the conjugate.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Job
open GI.RAM.First.Quartic.Inflation.Affine.Height

namespace Source

variable (u : Source) (j : u.w.Row)

abbrev label := u.w.index.symm j
abbrev lift := u.w.lift (u.label j)
abbrev onLift := (Affine.Nonprincipal.searchView u.s.view).restrict (u.lift j)
abbrev factors := u.w.liftedGenerators (u.label j)
abbrev lower := u.w.lowList (u.label j)
abbrev image := u.w.image (u.label j)
abbrev projection := u.w.projection (u.label j)
abbrev exposed := u.w.exposedFactor (u.label j)

theorem onLift_act : (u.onLift j).act = (Jobs.cover u.N).comp (u.lift j).subtype := by
  exact congrArg (fun f => f.comp (u.lift j).subtype) (Affine.Nonprincipal.search_act u.s.view)

theorem factors_eq :
    (u.factors j).map (u.onLift j).act = (u.w.factorGens (u.label j)).map (Jobs.cover u.N) := by
  rw [u.onLift_act]
  change (u.factors j).map (fun g => Jobs.cover u.N g.val) = _
  rw [factors,Seed.liftedGenerators,asMembers,List.map_map]
  exact List.attach_map_val (l := u.w.factorGens (u.label j)) (f := Jobs.cover u.N)

theorem lower_eq :
    (u.lower j).map (u.onLift j).act = u.w.lower.gens.map (Jobs.cover u.N) := by
  rw [u.onLift_act]
  change (u.lower j).map (fun g => Jobs.cover u.N g.val) = _
  rw [lower,Seed.lowList,asMembers,List.map_map,List.map_map]
  exact List.attach_map_val (l := u.w.lower.gens) (f := Jobs.cover u.N)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))

include hj in
theorem factorGens : PermList Γ (fun i =>
    ((u i).w.factorGens ((u i).label (j i))).map (Jobs.cover (u i).N)) := by
  have hx := (h.seed.position j hj).inv h.seed.degree
  apply Word.congr (h.seed.factorGens.conjugates hx h.seed.degree)
  intro i
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [Affine.Seed.initial,Seed.factorGens]
  simp only [List.map_map]
  apply List.map_congr_left
  intro g _
  simp [Source.label,Function.comp_def]

include hj in
theorem lifted : Shown Γ (fun i => (u i).onLift (j i)) (fun i => (u i).factors (j i)) := by
  apply Word.congr (h.factorGens j hj)
  intro i
  exact congrArg (Codec.permutation _).list.put ((u i).factors_eq (j i)).symm

theorem lower : Shown Γ (fun i => (u i).onLift (j i)) (fun i => (u i).lower (j i)) := by
  apply Word.congr h.seed.lo
  intro i
  exact congrArg (Codec.permutation _).list.put ((u i).lower_eq (j i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
