module

public import Isomorphism.Enumeration.Chief.Kernel
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-!
# Order and kernel of a projected simple section

Run the regular orbit traversal with the public work scale as fuel.
Its exact length is the order of the factor. A second traversal at
this length, followed by Schreier generators and compression, gives
the kernel list in the original numbered domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.View

open Formula Image GI.Faithful GI.Vector.Affine

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : View M u) (S : Subgroup M.G)

abbrev numberedSubgroup : Atom.View where
  G := S
  X := Fin (Fintype.card P)
  D := M.numberedDomain.restrict S
  n := Fintype.card P
  e := Equiv.refl _
  order := List.map_id _

include v in
theorem numberedSubgroup_list (s : List S) :
    (Codec.permutation m).list.put (s.map (u.comp S.subtype)) =
      (Codec.permutation (Fintype.card P)).list.put (s.map (numberedSubgroup S).act) := by
  have eq := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Descent.View

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.RAM.First.Quartic.LabelScheme GI.Enumeration

variable (hw : Num Γ (fun i => workScale (d i)))

include h ha hw

set_option maxHeartbeats 600000 in
theorem upperCount : Num Γ (fun i => Nat.card ((C i).upperRead (a i)).range) := by
  let : ∀ i, DecidableEq ((C i).movingType (a i)) := fun i => (C i).factorEq (a i)
  let q := fun i => (C i).upperRead (a i)
  let s := fun i => (C i).upperGenerators (a i)
  let ρ := fun i => SmallImage.regular (q i)
  let f := fun i => (u i).comp ((C i).upperSection (a i)).subtype
  let l := fun i => Sift.stages (ρ i) 1 (s i) (workScale (d i))
  have he (i : α) : (l i).length = Nat.card (q i).range := by
    have hh := SmallImage.length (q i) (s i) ((C i).upperGenerators_top (a i))
      (workScale (d i)) ((C i).upperRead_bound (a i))
    rw [SmallImage.images,List.length_map] at hh
    exact hh
  have hl := Seed.stages ρ (fun _ => 1) f s h.data.degree hw (h.upperWords a ha)
    (fun i => (he i).le.trans ((C i).upperRead_bound (a i))) (h.upperMatches a ha)
  exact (Atom.Probe.count (l := l) (f := fun i => f i) hl).congr he

theorem simpleOrder : Num Γ (fun i => Nat.card ((C i).movingType (a i))) :=
  (h.upperCount a ha hw).congr fun i => ((C i).moving_card (a i)).symm

theorem upperLow : PermList Γ (fun i =>
    ((C i).upperLow (a i)).map ((u i).comp ((C i).upperSection (a i)).subtype)) := by
  let : ∀ i, DecidableEq ((C i).movingType (a i)) := fun i => (C i).factorEq (a i)
  let q := fun i => (C i).upperRead (a i)
  let s := fun i => (C i).upperGenerators (a i)
  let ρ := fun i => SmallImage.regular (q i)
  let f := fun i => (u i).comp ((C i).upperSection (a i)).subtype
  let : ∀ i, Fintype (q i).range := fun i =>
    SmallImage.enumerate (q i) (s i) ((C i).upperGenerators_top (a i))
      (workScale (d i)) ((C i).upperRead_bound (a i))
  have hc : Num Γ (fun i => Fintype.card (q i).range) :=
    (h.upperCount a ha hw).congr fun _ => Nat.card_eq_fintype_card
  let l := fun i => Sift.orbitReps (ρ i) 1 (s i)
  have hs := h.upperWords a ha
  have hm : Seed.Matches Γ ρ (fun _ => 1) f := h.upperMatches a ha
  have hl := Seed.stages ρ (fun _ => 1) f s h.data.degree hc hs
    (fun _ => Sift.orbitReps_length _ _ _) hm
  have ht := Schreier.list (ρ := ρ) (x := fun _ => 1) (f := f) hm h.data.degree l hl s hs
  let k := fun i => Sift.stabilizerList (ρ i) 1 (s i)
  let V := fun i => Descent.View.numberedSubgroup ((C i).upperSection (a i))
  have hv : PermList Γ (fun i => (k i).map (V i).act) :=
    Word.congr ht fun i => (h.view i).numberedSubgroup_list _ (k i)
  have hn : Num Γ (fun i => (V i).n) :=
    h.data.degree.congr fun i => (h.view i).size.symm
  apply Word.congr (Atom.Probe.short V k hn hv)
  intro i
  exact ((h.view i).numberedSubgroup_list _ ((C i).upperLow (a i))).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
