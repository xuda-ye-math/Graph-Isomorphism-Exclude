module

public import GIReduce.Abelian.Preliminary.Quartic.Centers.Pairs
public import GIReduce.Abelian.Preliminary.Cover.Chart
public import GIReduce.Abelian.Preliminary.Cover.Graph

@[expose] public section

/-!
# Numbering the aligned pair cover

Both blocks use the original point numbers. A sift on the original
center preimage verifies membership before a pair is encoded. This
also specifies the behavior on arbitrary inputs to the dialogue.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful GI.Faithful.Linked.Presented.Side Centers GI.Service

variable {n : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]

def carrier : Subgroup (Perm (n+n)) :=
  (pairs q Z).map (productAction H.subtype H.subtype)

noncomputable def number : pairs q Z ≃* carrier q Z :=
  (pairs q Z).equivMapOfInjective _ (productAction_injective _ _
    H.subtype_injective H.subtype_injective)

noncomputable def read : carrier q Z →* H × H :=
  (pairs q Z).subtype.comp (number q Z).symm.toMonoidHom

theorem read_injective : Function.Injective (read q Z) :=
  (pairs q Z).subtype_injective.comp (number q Z).symm.injective

theorem read_mem (x : carrier q Z) : read q Z x ∈ pairs q Z :=
  ((number q Z).symm x).property

theorem read_number (x : pairs q Z) : read q Z (number q Z x) = x.val :=
  congrArg Subtype.val ((number q Z).symm_apply_apply x)

theorem read_range : (read q Z).range = pairs q Z := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact read_mem q Z x
  exact fun x hx => ⟨number q Z ⟨x,hx⟩,read_number q Z _⟩

theorem numbered (x : carrier q Z) :
    productAction H.subtype H.subtype (read q Z x) = x.val :=
  congrArg Subtype.val ((number q Z).apply_symm_apply x)

def view : Domain (carrier q Z) (Fin (n+n)) where
  ρ := RightAction.ofPerm (carrier q Z).subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact (carrier q Z).subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

theorem view_action : (view q Z).ρ.toPerm = (carrier q Z).subtype :=
  RightAction.toPerm_ofPerm _

variable {t : ℕ} {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

include hw in
theorem test_iff (x : H × H) :
    C.view.member W (x.1 * x.2⁻¹) ↔ x ∈ pairs q Z := by
  rw [C.view.member_iff,hw,Subgroup.mem_comap,map_mul,map_inv,mem_pairs]

def enter (x : H × H) : carrier q Z :=
  if h : C.view.member W (x.1 * x.2⁻¹) then
    ⟨productAction H.subtype H.subtype x,⟨x,(test_iff q Z C W hw x).mp h,rfl⟩⟩
  else 1

theorem read_enter (x : H × H) (hx : x ∈ pairs q Z) : read q Z (enter q Z C W hw x) = x := by
  rw [enter,dite_eq_left ((test_iff q Z C W hw x).mpr hx)]
  exact read_number q Z ⟨x,hx⟩

theorem enter_read (x : carrier q Z) : enter q Z C W hw (read q Z x) = x :=
  read_injective q Z (read_enter q Z C W hw _ (read_mem q Z x))

end GI.Abelian.Preliminary.Paired
