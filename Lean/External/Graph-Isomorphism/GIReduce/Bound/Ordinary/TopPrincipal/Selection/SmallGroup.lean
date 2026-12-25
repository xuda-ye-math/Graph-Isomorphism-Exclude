module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.AtomLabel
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Presentation

@[expose] public section

/-!
# Local groups for moving small slots

For an alternating slot the local group is the formal image of the
ordered subset stabilizer. For another simple slot it is the actual
automorphism image of the full slot stabilizer. Both groups come
with a full list and a reading of the actual stationary subgroup.
-/

namespace GI.Vector

open Equiv

namespace Coordinates

structure SmallGroup {H S : Type} [Group H] (π : H →* Perm S) (i : S)
    (T : Type) [Group T] (width : ℕ) where
  L : Type
  [group : Group L]
  [finite : Finite L]
  [dec : DecidableEq L]
  read : SlotOrbit.Fix π i →* L
  source : IsSection (MulAut T) L
  size : Nat.card L ≤ 2 ^ width
  roster : List L
  full : ∀ g, g ∈ roster

attribute [instance] SmallGroup.group SmallGroup.finite SmallGroup.dec

end Coordinates

noncomputable section

namespace Affine.Frame.Selection

open GI.Vector.Source.Atoms GI.Vector.Coordinates GI.FiniteAlgebra.Transport
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {A : N.Packing K a R} (z : Selection A) [DecidableEq z.family.I]

def slotGens (i : z.family.I) : List (z.slotStabilizer i) :=
  asMembers _ (Sift.stabilizerList (RightAction.ofPerm z.π) i N.gens)
    (by rw [Sift.stabilizerList_correct,N.generated,top_inf_eq])

theorem slotGens_top (i : z.family.I) : listGroup (z.slotGens i) = ⊤ :=
  asMembers_generated _ _ _

theorem slotGens_length (i : z.family.I) :
    (z.slotGens i).length ≤ Fintype.card z.family.I * (2 * N.gens.length) := by
  rw [slotGens,asMembers,List.length_map,List.length_attach]
  exact Sift.stabilizerList_length _ _ _

namespace AtomLabel

variable {z} {H : Subgroup N.G} (D : z.AtomLabel H)

def ambientGens (i : z.family.I) (hi : D.C i) : List (Perm (D.Ω i hi)) :=
  (z.slotGens i).map (z.localPerm i (D.model i hi) (D.seven i hi))

theorem ambientGens_eq (i : z.family.I) (hi : D.C i) :
    listGroup (D.ambientGens i hi) = D.ambient i hi := by
  rw [ambientGens,listGroup_map,slotGens_top,ambient,MonoidHom.range_eq_map]

abbrev GroupAt (i : D.Small) :=
  SmallGroup D.split.moving i (z.family.T i.val) (100000 * (adaptive d N.dimension).r ^ 2)

def atomic (i : D.Small) (hi : D.C i.val) : D.GroupAt i where
  L := formal (D.B i.val hi) (D.ambient i.val hi)
  read := (D.readFixed i.val hi).comp (D.split.atSmall i)
  source := formal_section _ _ (D.model i.val hi) (D.seven i.val hi)
  size := adaptive_small _ _ (D.small_test i hi)
  roster := localList _ _ (D.ambientGens i.val hi) (D.ambientGens_eq i.val hi)
  full := localList_full _ _ _ _

variable (main : GI.CFSG.Factors)

def plain (i : D.Small) (hi : ¬ Simple.NaturalAlternating (z.family.T i.val)) : D.GroupAt i := by
  let f := z.localAut i.val
  have h : IsSection (MulAut (z.family.T i.val)) f.range :=
    ⟨f.range,MonoidHom.id _,Function.surjective_id⟩
  have he := z.uncompressed main i.val hi h
  let _ := Classical.typeDecidableEq (MulAut (z.family.T i.val))
  exact
    { L := f.range
      read := f.rangeRestrict.comp ((SlotOrbit.up z.π H i.val).comp (D.split.atSmall i))
      source := h
      size := he
      roster := SmallImage.images f (z.slotGens i.val) _
      full := SmallImage.full f _ (z.slotGens_top i.val) _ he }

variable (hC : ∀ i, ¬ D.C i → ¬ Simple.NaturalAlternating (z.family.T i))

def smallGroup (i : D.Small) : D.GroupAt i :=
  if hi : D.C i.val then D.atomic i hi else D.plain main i (hC i.val hi)

theorem smallGroup_atomic (i : D.Small) (hi : D.C i.val) :
    D.smallGroup main hC i = D.atomic i hi :=
  dite_eq_left hi

theorem smallGroup_plain (i : D.Small) (hi : ¬ D.C i.val) :
    D.smallGroup main hC i = D.plain main i (hC i.val hi) :=
  dite_eq_right hi

end AtomLabel
end Affine.Frame.Selection
end
end GI.Vector
