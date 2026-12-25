module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Partition
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Representative

@[expose] public section

/-!
# Local rosters from the projective stabilizer words

The existing word search for a projective slot already covers the
induced automorphism group. For a recognized slot we keep the words
which preserve all four subsets and take their formal readings. The
roster constructor removes repeated readings in their listed order.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors) (i : C.activeSlots)

include main in
theorem movingAut_all (g : C.slotFix i) :
    ∃ h ∈ C.activeRepresentatives i, C.movingAut i h = C.movingAut i g := by
  let a := (C.localFactor main i).read g
  refine ⟨C.activeRepresentative main i a,C.activeRepresentative_mem main i a,?_⟩
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← C.fixed_iff,← C.activeRead_ker main i]
  erw [map_mul,map_inv,C.activeRepresentative_read]
  exact mul_inv_cancel _

theorem letterPerm_all (hi : C.needsLetters i) (g : (C.letterPerm i main hi).range) :
    ∃ h ∈ C.activeRepresentatives i, C.letterPerm i main hi h = g.val := by
  obtain ⟨k,hk⟩ := g.property
  obtain ⟨h,hh,he⟩ := C.movingAut_all main i k
  refine ⟨h,hh,?_⟩
  have hπ := congrArg (fun t =>
    (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
      (C.letterSeven i main hi))).symm ((MulAut.congr (C.letterModel i main hi)) t)) he
  exact hπ.trans hk

abbrev plainList :=
  (C.activeRepresentatives i).map (C.movingAut i).rangeRestrict

namespace AtomRow

variable {C} (z : C.AtomRow) (i : C.activeSlots) (hi : C.needsLetters i)

def token (g : C.slotFix i) : Option (formal (z.sets i hi) (z.ambient i hi)) :=
  let k := C.letterPerm i z.main hi g
  if h : ∀ x, pattern (z.sets i hi) (k x) = pattern (z.sets i hi) x then
    some (toFormal _ _ ⟨k,⟨g,rfl⟩,h⟩)
  else none

theorem token_eq (g : C.slotFix i) (k : stabilizer (z.sets i hi) (z.ambient i hi))
    (h : C.letterPerm i z.main hi g = k.val) :
    z.token i hi g = some (toFormal _ _ k) := by
  have hk := k.property.2
  rw [← h] at hk
  unfold token
  dsimp only
  rw [dite_eq_left hk]
  exact congrArg (fun m => some (toFormal _ _ m)) (Subtype.ext h)

def atomList :=
  (C.activeRepresentatives i).filterMap (z.token i hi)

theorem atomList_full (x : formal (z.sets i hi) (z.ambient i hi)) : x ∈ z.atomList i hi := by
  obtain ⟨k,rfl⟩ := toFormal_surjective _ _ x
  obtain ⟨g,hg,he⟩ := C.letterPerm_all z.main i hi ⟨k.val,k.property.1⟩
  exact List.mem_filterMap.mpr ⟨g,hg,z.token_eq i hi g k he⟩

include z in
theorem plainList_full (x : (C.movingAut i).range) : x ∈ C.plainList i := by
  obtain ⟨g,hg⟩ := x.property
  obtain ⟨k,hk,he⟩ := C.movingAut_all z.main i g
  exact List.mem_map.mpr ⟨k,hk,Subtype.ext (he.trans hg)⟩

abbrev GroupAt (a : z.Small) :=
  SmallGroup z.split.moving a (C.movingType a.val) (adaptiveWidth d N.dimension)

def atomic (a : z.Small) (h : C.needsLetters a.val) : z.GroupAt a where
  L := formal (z.sets a.val h) (z.ambient a.val h)
  read := (z.readFixed a.val h).comp (z.split.atSmall a)
  source := formal_section _ _ (C.letterModel _ _ h) (C.letterSeven _ _ h)
  size := adaptive_small _ _ (z.small_test a h)
  roster := z.atomList a.val h
  full := z.atomList_full a.val h

def plain (a : z.Small) (h : ¬ C.needsLetters a.val) : z.GroupAt a := by
  let f := C.movingAut a.val
  let _ := Classical.typeDecidableEq (MulAut (C.movingType a.val))
  exact
    { L := f.range
      read := f.rangeRestrict.comp ((SlotOrbit.up C.activePerm z.group a.val).comp
        (z.split.atSmall a))
      source := ⟨f.range,MonoidHom.id _,Function.surjective_id⟩
      size := f.range.card_le_card_group.trans (C.plain_bound _ z.main h)
      roster := C.plainList a.val
      full := z.plainList_full _ }

def smallGroup (a : z.Small) : z.GroupAt a :=
  if h : C.needsLetters a.val then z.atomic a h else z.plain a h

theorem smallGroup_atomic (a : z.Small) (h : C.needsLetters a.val) :
    z.smallGroup a = z.atomic a h := dite_eq_left h

theorem smallGroup_plain (a : z.Small) (h : ¬ C.needsLetters a.val) :
    z.smallGroup a = z.plain a h := dite_eq_right h

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
