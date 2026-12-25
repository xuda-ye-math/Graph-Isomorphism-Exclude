module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Rows
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Layers
public import GIMachine.Quartic.Affine.Height.Enumerate.Result
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Factor

@[expose] public section

/-!
# Reading the ordered projections of one moving layer

Restriction only attaches a subgroup membership proof to each
displayed generator. Both ends are processed in their original
order. The projection routine returns the actual list of kernels.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)

include h

open GI.Abelian.Heavy GI.Service GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows

variable (j : ∀ i, (C i).ActivePerfect)
    (hj : Num Γ (fun i => (j i).val.val))

abbrev upperView (i : α) :=
  (Nonprincipal.searchView (h.view i)).restrict ((C i).upper (j i).val).group

theorem upper_act (i : α) :
    (h.upperView j i).act = (u i).comp ((C i).upper (j i).val).group.subtype :=
  (Atom.View.restrict_act _ _).trans (congrArg (fun f =>
    f.comp ((C i).upper (j i).val).group.subtype) (Nonprincipal.search_act (h.view i)))

include hj

theorem fullUpper :
    Shown Γ (h.upperView j) (fun i => Compute.full ((C i).upper (j i).val)) := by
  apply Word.congr (h.survey.level (fun i => (j i).val.succ) (hj.add (Num.const _ 1)))
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [h.upper_act j i]
  let A := (C i).upper (j i).val
  change A.gens.map (u i) = (liftList A.group A.gens A.generated.le).map (u i ∘ A.group.subtype)
  rw [← List.map_map,liftList_map]

theorem insideLower :
    Shown Γ (h.upperView j) (fun i => (Compute.inside ((C i).lower (j i).val)
      ((C i).upper (j i).val) ((C i).step (j i).val).strict.le).gens) := by
  apply Word.congr (h.survey.level (fun i => (j i).val.castSucc) hj)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [h.upper_act j i]
  let B := (C i).lower (j i).val
  let A := (C i).upper (j i).val
  change B.gens.map (u i) =
    (liftList A.group B.gens (B.generated.le.trans ((C i).step (j i).val).strict.le)).map
      (u i ∘ A.group.subtype)
  rw [← List.map_map,liftList_map]

theorem activeMaps :
    Visible Γ (h.upperView j) (fun i => Compute.full ((C i).upper (j i).val))
      (fun i => ((C i).activeMaps (j i)).maps) :=
  enumerates (h.upperView j) _ (fun i => Compute.generated ((C i).upper (j i).val))
    (fun i => Compute.inside ((C i).lower (j i).val) ((C i).upper (j i).val)
      ((C i).step (j i).val).strict.le)
    h.data.degree (h.fullUpper j hj) (h.insideLower j hj)

theorem activeDenominator (k : ∀ i, ((C i).activeMaps (j i)).Index)
    (hk : Num Γ (fun i => (k i).val)) :
    PermList Γ (fun i => ((C i).activeDenominator (j i) (k i)).map (u i)) := by
  have t := RowMarks.select_factor (v := h.upperView j)
    (s := fun i => Compute.full ((C i).upper (j i).val))
    (l := fun i => ((C i).activeMaps (j i)).maps) (h.activeMaps j hj) k hk
  have hu := h.fullUpper j hj
  have hl := t.restrict (fun i => Compute.generated ((C i).upper (j i).val))
    h.data.degree hu (fun i => Compute.full ((C i).upper (j i).val)) hu
  apply Word.congr hl
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [h.upper_act j i,
    Frame.Chief.activeDenominator,List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

