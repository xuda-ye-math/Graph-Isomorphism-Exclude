module

public import GIReduce.Bound.Height.Meeting.Merge

@[expose] public section

/-!
# Embedding common row images into their ambient rows

The induced action of the common subgroup on one row is obtained
by restriction of the patch action. This gives an explicit
injective homomorphism for each intrinsic row image, without
transitivity or a surjective map onto the old top.
-/

namespace GI.Faithful.Linked.Presented.Common

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (C : x.Common)

def host : Numbered d (s+n) C.group where
  action := C.presented.cover
  injective := C.presented.faithful
  gens := C.source
  generated := C.generated_source
  classBound := GammaHat.of_injective C.group.subtype C.group.subtype_injective
    x.enlargement.classBound

def kernel : C.projection.top.ker →* x.P.read.ker :=
  (C.group.subtype.comp C.projection.top.ker.subtype).codRestrict _ fun y =>
    congrArg Subtype.val (MonoidHom.mem_ker.mp y.property)

variable (i : Fin k)

noncomputable def image : C.projection.top.ker →* x.Source i :=
  (Pi.evalMonoidHom x.Source i).comp ((Copies.rows x.P).comp C.kernel)

theorem image_one (y : C.projection.top.ker) :
    C.image i y = 1 ↔ x.P.patch i (C.kernel y) = 1 := by
  change Copies.rows x.P (C.kernel y) i = 1 ↔ _
  rw [← (Copies.patch x.P i).injective.eq_iff,Copies.patch_rows,map_one]
  exact Subtype.ext_iff

theorem image_kernel : (C.image i).ker = C.projection.original.null i := by
  ext y
  rw [MonoidHom.mem_ker,C.image_one,x.P.patch_one]
  constructor
  · exact fun h => ⟨y.property,fun t ht => (C.projection.fixed_iff _ _).mpr (h t ht)⟩
  exact fun h t ht => (C.projection.fixed_iff _ _).mp (h.2 t ht)

noncomputable def induce {H T : Type} [Group H] [Group T]
    (p : H →* T) (N : Subgroup H) [N.Normal] (h : p.ker = N) : (H ⧸ N) ≃* p.range :=
  (QuotientGroup.quotientMulEquivOfEq h.symm).trans (QuotientGroup.quotientKerEquivRange p)

noncomputable def rowEquiv : C.presented.Source i ≃* (C.image i).range :=
  @induce C.projection.top.ker (x.Source i) _ _ (C.image i)
    (C.projection.original.null i) (C.projection.original.null_normal i) (C.image_kernel i)

noncomputable def row : C.presented.Source i →* x.Source i :=
  (C.image i).range.subtype.comp (C.rowEquiv i).toMonoidHom

theorem row_injective : Function.Injective (C.row i) :=
  (C.image i).range.subtype_injective.comp (C.rowEquiv i).injective

theorem row_val (z : C.projection.top.ker) :
    C.row i (C.projection.original.coordinate i z) = Copies.rows x.P (C.kernel z) i := rfl

variable [Finite G] [Finite Q]

omit [Finite Q] in
theorem row_order : Nat.card (C.presented.Source i) ≤ Nat.card (x.Source i) :=
  Nat.card_le_card_of_injective _ (C.row_injective i)

theorem row_mass : mass (C.presented.Source i) ≤ mass (x.Source i) :=
  (mass.congr (C.rowEquiv i)).le.trans (mass.mono _)

end GI.Faithful.Linked.Presented.Common
