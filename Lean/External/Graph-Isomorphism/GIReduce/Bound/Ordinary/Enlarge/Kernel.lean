module

public import GIReduce.Bound.Ordinary.Enlarge.Recover

@[expose] public section

/-!
# The numbered kernel of the enlarged projection

Sending a restoration request compresses the input lists and changes
the ambient group. The top quotient does not change. Recover the
original kernel by a computable inverse on the permutation cover.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

abbrev numberedCover := x.enlargement.withKernel x.P.quotient x.relations x.kernel_eq

abbrev Carrier := x.enlargement.action.range

def readTop : x.Carrier →* Q := x.enlargement.readMap x.P.read

theorem readTop_onto : Function.Surjective x.readTop :=
  x.P.read_onto.comp x.enlargement.equiv.symm.surjective

def topAction := x.numbered.action.comp x.readTop

theorem top_ker : x.topAction.ker = x.readTop.ker := by
  ext g
  change x.numbered.action (x.readTop g) = 1 ↔ x.readTop g = 1
  rw [← x.numbered.action.map_one]
  exact x.numbered.injective.eq_iff

theorem full_kernel : x.numberedCover.denominator ≤ x.readTop.ker := by
  intro g hg
  exact x.P.denominator_le ((x.P.quotient_eq (x.enlargement.equiv.symm g)).mp hg)

def kernelGens : List x.Carrier :=
  compressWith x.enlargement.member (x.pieces.map x.enlargement.action.rangeRestrict)

theorem kernel_generated : listGroup x.kernelGens = x.readTop.ker := by
  rw [kernelGens,listGroup_compressWith x.enlargement.member_spec,listGroup_map,x.pieces_eq,
    readTop,x.enlargement.read_ker]

theorem kernel_short : x.kernelGens.length ≤ (s+n)^2 := by
  have h := compressWith_length x.Carrier.subtype x.Carrier.subtype_injective
    x.enlargement.member_spec (x.pieces.map x.enlargement.action.rangeRestrict)
  rwa [Nat.card_fin,← pow_two] at h

def unpack : x.readTop.ker ≃* x.P.read.ker where
  toFun g := ⟨x.enlargement.equiv.symm g.val,g.property⟩
  invFun h := ⟨x.enlargement.equiv h.val,by
    change x.P.read (x.enlargement.equiv.symm (x.enlargement.equiv h.val)) = 1
    rw [MulEquiv.symm_apply_apply]
    exact h.property⟩
  left_inv g := Subtype.ext (x.enlargement.equiv.apply_symm_apply g.val)
  right_inv h := Subtype.ext (x.enlargement.equiv.symm_apply_apply h.val)
  map_mul' g h := Subtype.ext (map_mul x.enlargement.equiv.symm g.val h.val)

def view : x.numberedCover.denote →* (x.P.hull ⧸ x.P.denominator) :=
  QuotientGroup.kerLift (x.enlargement.readMap x.P.quotient)

theorem view_injective : Function.Injective x.view := QuotientGroup.kerLift_injective _

theorem view_project (g : x.Carrier) :
    x.view (x.numberedCover.project g) = x.P.quotient (x.enlargement.equiv.symm g) := rfl

theorem view_kernel (g : x.readTop.ker) :
    x.view (x.numberedCover.project g.val) = x.P.quotient (x.unpack g).val := rfl

theorem view_one (y : x.numberedCover.denote) : x.view y = 1 ↔ y = 1 := by
  rw [← x.view.map_one]
  exact x.view_injective.eq_iff

end GI.Faithful.Linked.Presented
