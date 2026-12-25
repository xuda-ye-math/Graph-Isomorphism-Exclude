module

public import Isomorphism.LogSquared.PerfectRAM.Numbered
public import Isomorphism.LogSquared.PerfectRAM.Cover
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

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.Affine (Marker)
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
    (s : List N.G) [(listGroup s).Normal] (a : w.Orbit s) (z : Marker w (w.orbitRep s a))
    (hs : N.action.Simple) (hn : ¬ GI.Vector.Affine.Principal N.action x.f)
    (b : w.Orbit s) (y : Marker.stabilizerImage s a z) :
    (Marker.through s a z hs hn b).lift y =
      ((w.orbitCover s a hs hn).lifts (Marker.localPerm s a z)).pick y.val := by
  dsimp only [Marker.through,Marker.lifts,
    Marker.numbered,GI.Vector.Affine.Frame.lifts,Lifts.compute]
  exact preimage_eq (N.numberedDomain.restrict (w.OrbitStab s a)).ρ.toPerm
    (N.numberedDomain.restrict (w.OrbitStab s a)).faithful
    (Marker.localPerm s a z) (w.orbitGens s a) y

namespace Source

variable (u : Source) (main : GI.CFSG) (a b : u.Orbit)

abbrev through := Marker.through u.s.gamma a (u.choice main a) u.task.leaf.simple u.hn b
abbrev pick (g : u.imageGroup main a) := (u.lifted main a).pick g

theorem chosen (g : u.imageGroup main a) :
    (u.through main a b).lift g = ((u.cover a).lifts (u.perm main a)).pick g.val :=
  ShortPerfect.chosen u.w u.s.gamma a (u.choice main a) u.task.leaf.simple u.hn b g

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (main : GI.CFSG) (hp : Num Γ (fun i => (Scales.mk (u i).s.x.d).P))
    (hd : Num Γ (fun i => (u i).s.x.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include hp hd ha

set_option maxHeartbeats 1600000 in
theorem pick (g : ∀ i, (u i).imageGroup main (a i))
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Scan.Table Γ (fun i => (u i).embed (a i) ((u i).pick main (a i) (g i))) := by
  have projected : PermList Γ (fun i => ((u i).cover (a i)).gens.map ((u i).perm main (a i))) := by
    dsimp only [Source.cover,GI.Vector.Affine.Job.Seed.orbitCover]
    exact h.projected main hp hd a ha
  have p := Affine.TopOnly.pick (h.cover a a ha ha) (fun i => (u i).coverView (a i))
    (fun i => (u i).perm main (a i)) (h.degree main hp hd a ha) projected
    (fun i => (g i).val) hg
  apply Word.congr p
  intro i
  exact congrArg (fun y => (Codec.permutation _).put ((u i).embed (a i) y))
    ((u i).chosen main (a i) (a i) (g i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
