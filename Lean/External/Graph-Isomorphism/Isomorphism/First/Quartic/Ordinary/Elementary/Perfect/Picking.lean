module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Numbered
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Cover
public import GIMachine.Quartic.Affine.TopOnly.Result

@[expose] public section

/-!
# Matching the two paired lifts

The orbit construction regards the target as a subgroup of a symmetric
group. The general affine lift uses the entire symmetric group instead.
Both constructions have identical paired columns and identical target
columns, so their chosen preimages agree in the faithful source action.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

private theorem preimage_eq {G : Type} [Group G] {m n : ℕ}
    (u : G →* Perm m) (hu : Function.Injective u) (v : G →* Perm n)
    (s : List G) (y : v.range) :
    Lifts.preimage u v.range.subtype v.rangeRestrict s y =
      Lifts.preimage u (MonoidHom.id _) v s y.val := by
  apply hu
  rw [Affine.TopOnly.Columns.pick_eq,Affine.TopOnly.Columns.pick_eq]
  rfl

private theorem chosen {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (a : w.Orbit s)
    (hs : N.action.Simple) (hn : ¬ GI.Vector.Affine.Principal N.action x.f)
    (b : w.Orbit s) (y : w.OrbitPermImage s a) :
    (w.orbitThrough s a hs hn b).lift y =
      ((w.orbitCover s a hs hn).lifts (w.orbitPerm s a)).pick y.val := by
  dsimp only [GI.Vector.Affine.Job.Seed.orbitThrough,GI.Vector.Affine.Job.Seed.orbitLifts,
    GI.Vector.Affine.Job.Seed.orbitNumbered,GI.Vector.Affine.Frame.lifts,Lifts.compute]
  exact preimage_eq (N.numberedDomain.restrict (w.OrbitStab s a)).ρ.toPerm
    (N.numberedDomain.restrict (w.OrbitStab s a)).faithful
    (w.orbitPerm s a) (w.orbitGens s a) y

namespace Source

variable (u : Source) (a b : u.Orbit)

abbrev through := u.w.orbitThrough u.s.gamma a u.task.leaf.simple u.hn b
abbrev pick (g : u.imageGroup a) := (u.lifted a).pick g

theorem chosen (g : u.imageGroup a) :
    (u.through a b).lift g = ((u.cover a).lifts (u.perm a)).pick g.val :=
  Perfect.chosen u.w u.s.gamma a u.task.leaf.simple u.hn b g

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include hw ha

set_option maxHeartbeats 1600000 in
theorem pick (g : ∀ i, (u i).imageGroup (a i))
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Scan.Table Γ (fun i => (u i).embed (a i) ((u i).pick (a i) (g i))) := by
  have projected : PermList Γ (fun i => ((u i).cover (a i)).gens.map ((u i).perm (a i))) := by
    dsimp only [Source.cover,GI.Vector.Affine.Job.Seed.orbitCover]
    exact h.projected hw a ha
  have p := Affine.TopOnly.pick (h.cover a a ha ha) (fun i => (u i).coverView (a i))
    (fun i => (u i).perm (a i)) (h.degree hw a ha) projected
    (fun i => (g i).val) hg
  apply Word.congr p
  intro i
  exact congrArg (fun y => (Codec.permutation _).put ((u i).embed (a i) y))
    ((u i).chosen (a i) (a i) (g i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
