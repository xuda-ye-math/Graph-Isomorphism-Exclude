module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Location
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Factors
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Ordered generators of an entire orbit product

For the chosen orbit, concatenate the lifted factor lists in roster
order. Compress the result on the faithful leaf domain. This is the
subgroup whose fixed rows define the quotient coordinate system.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source) (a : u.Orbit)

abbrev members := (u.w.positionList u.s.gamma a).dedup
abbrev product := u.w.orbitLiftGens u.s.gamma a

theorem label_at (j : u.Position a) : u.label (u.row a j) = j.val :=
  u.w.index.symm_apply_apply _

theorem flatten :
    u.product a = u.N.domain.reduce ((u.members a).flatMap
      (fun j => u.w.factorGens (u.label (u.row a j)))) := by
  unfold product GI.Vector.Affine.Job.Seed.orbitLiftGens members
  rw [List.dedup_eq_self.mpr (u.no_duplicates a),← u.selected_eq,List.flatMap_map]
  simp only [u.label_at]

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem product (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((u i).product (a i)).map (Jobs.cover (u i).N)) := by
  let m := fun i => (u i).width (a i)
  have hs := h.pull (Δ := Γ.bindFin m) Sigma.fst some (fun _ _ => rfl)
  have hr := hs.original (fun t => a t.1) (ha.liftFin m) Sigma.snd (Num.finIndex Γ m)
  let L := fun i => (u i).members (a i)
  let f := fun i (j : (u i).Position (a i)) =>
    (u i).w.factorGens ((u i).label ((u i).row (a i) j))
  have hg := Atom.Probe.collect (l := L)
    (fun i j => (f i j).map (Jobs.cover (u i).N)) (h.width a ha)
    (hs.factorGens (fun t => (u t.1).original (a t.1) t.2) hr)
  apply Word.congr (hg.compressed h.seed.degree)
  intro i
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [(u i).flatten,Atom.Grow.reduce_map _ _ (u i).s.view.faithful,List.map_flatMap]

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
