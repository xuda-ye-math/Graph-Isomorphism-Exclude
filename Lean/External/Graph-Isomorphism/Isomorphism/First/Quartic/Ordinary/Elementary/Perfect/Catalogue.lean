module

public import Isomorphism.SingleExponential.Ordinary.Alphabet.Visible
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Factors
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Membership

@[expose] public section

/-!
# Computing the permutation model of a simple factor

The quotient exposure and its forward map operate on the ordered lift
and denominator. The resulting action presents precisely the quotient
used for the alphabet, without requiring a choice of a simple factor
isomorphism or a table of its elements as additional input.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open Rows.RowMarks

namespace Source

variable (u : Source) (j : u.w.Row)

abbrev display : Atom.View :=
  letI := u.w.imageEq (u.label j)
  Atom.View.ofDomain (u.w.imageDomain (u.label j))

abbrev images := u.w.imageGenerators (u.label j)

theorem image_size : Nat.card (u.image j) ≤ GI.Enumeration.workScale u.s.a.d :=
  (u.w.embeds_image (u.label j)).card.trans
    (GI.Enumeration.factorial_le_work _)

def catalogue : Catalogue where
  v := u.display j
  finite := inferInstanceAs (Finite (u.image j))
  simple := u.w.simple_image _
  perfect := u.w.perfect_image _
  s := u.images j
  hs := u.w.imageGenerators_eq _
  cap := GI.Enumeration.workScale u.s.a.d
  bound := u.image_size j

set_option maxHeartbeats 800000 in
theorem projection_act (g : u.lift j) :
    (u.display j).act (u.projection j g) =
      (Enumerate.view (u.exposed j)).act (u.w.exposedMap (u.label j) g) := by
  let E := u.exposed j
  let f := (Enumerate.view E).e.permCongr
  change f ((RightAction.ofPerm (E.A.subtype.comp (u.w.imageMap (u.label j)))).toPerm
    (u.projection j g)) = f ((RightAction.ofPerm E.A.subtype).toPerm (u.w.exposedMap _ g))
  apply congrArg f
  have left := DFunLike.congr_fun
    (RightAction.toPerm_ofPerm (E.A.subtype.comp (u.w.imageMap (u.label j)))) (u.projection j g)
  have right := DFunLike.congr_fun (RightAction.toPerm_ofPerm E.A.subtype)
    (u.w.exposedMap (u.label j) g)
  exact left.trans ((congrArg Subtype.val (u.w.readImage_eq (u.label j) g)).trans right.symm)

theorem display_eq :
    (u.images j).map (u.display j).act =
      (u.factors j).map ((Enumerate.view (u.exposed j)).act.comp (u.w.exposedMap (u.label j))) := by
  change ((u.factors j).map (u.projection j)).map ((u.display j).act : u.image j → _) = _
  erw [List.map_map]
  exact List.map_congr_left fun g _ => u.projection_act j g

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))

include hj

set_option maxHeartbeats 750000 in
theorem display :
    Num Γ (fun i => ((u i).display (j i)).n) ∧
      Shown Γ (fun i => (u i).display (j i)) (fun i => (u i).images (j i)) := by
  let : ∀ i, IsSimpleGroup ((u i).image (j i)) := fun i => (u i).w.simple_image _
  obtain ⟨hn,hg⟩ := Enumerate.forward (Γ := Γ) (fun i => (u i).onLift (j i))
    (fun i => (u i).factors (j i)) (fun i => (u i).w.liftedGenerators_eq _)
    (T := fun i => ↥((u i).image (j i))) (fun i => (u i).projection (j i))
    (fun i => (u i).w.projection_onto _) (fun i => (u i).lower (j i))
    (fun i => (u i).w.lowList_eq _) h.seed.degree (h.lifted j hj) (h.lower j)
  refine ⟨hn,Word.congr hg ?_⟩
  intro i
  exact congrArg (Codec.permutation _).list.put ((u i).display_eq (j i)).symm

theorem catalogue (hw : Num Γ (fun i => Timing.work (u i).s.a.d)) :
    Catalogue.Display Γ (fun i => (u i).catalogue (j i)) :=
  Catalogue.display (fun i => (u i).s.a.d) hw (h.display j hj).1 (h.display j hj).2
    (fun i => (u i).w.embeds_image ((u i).label (j i))) (fun _ => rfl)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
