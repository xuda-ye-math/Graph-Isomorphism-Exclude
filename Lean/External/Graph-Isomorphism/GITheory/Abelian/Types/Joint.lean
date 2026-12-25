module

public import GITheory.Abelian.Types.Kernels
public import GITheory.Abelian.Types.Table

@[expose] public section

/-!
# Joint images for the homogeneous children

The local group is the joint image of a full stabilizer on its top and its
column. Its kernel over the top is exactly the column image of the original
normal subgroup, even if the full stabilizer acts nonfaithfully on the column.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable [H.Normal] (a : Index ρ H)

abbrev Top := (topAction ρ H).stabilizer a

def topMap : stabilizer a →* Top a :=
  ((QuotientGroup.mk' H).comp (stabilizer a).subtype).codRestrict (Top a)
    (fun g => (top_apply a g.val).trans g.property)

theorem topMap_onto : Function.Surjective (topMap a) := by
  intro q
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective H q.val
  have he : g ∈ stabilizer a := by
    change (action ρ H).act a g = a
    rw [← top_apply]
    change (topAction ρ H).act a (QuotientGroup.mk' H g) = a
    rw [hg]
    exact q.property
  exact ⟨⟨g,he⟩,Subtype.ext hg⟩

theorem topMap_kernel (g : stabilizer a) :
    topMap a g = 1 ↔ g.val ∈ H := by
  rw [← Subtype.val_inj]
  exact QuotientGroup.eq_one_iff g.val

def joint := (topMap a).prod (localAction a).left

abbrev Local := (joint a).range

def read : Local a →* Top a :=
  (MonoidHom.fst _ _).comp (Local a).subtype

def matrix : Local a →* (part a ≃ₗ[F] part a) :=
  (MonoidHom.snd _ _).comp (Local a).subtype

abbrev send := (joint a).rangeRestrict

theorem read_send (g : stabilizer a) : read a (send a g) = topMap a g := rfl

theorem read_surjective : Function.Surjective (read a) := by
  intro q
  obtain ⟨g,hg⟩ := topMap_onto a q
  exact ⟨send a g,hg⟩

def includeKernel : H →* stabilizer a :=
  Subgroup.inclusion (fun _ hg => fixes a hg)

def kernelMap : H →* (read a).ker :=
  ((send a).comp (includeKernel a)).codRestrict (read a).ker
    (fun g => (topMap_kernel a (includeKernel a g)).mpr g.property)

theorem kernelMap_surjective : Function.Surjective (kernelMap a) := by
  intro z
  obtain ⟨x,hx⟩ := (joint a).rangeRestrict_surjective z.val
  have ht : topMap a x = 1 :=
    (congrArg (read a) hx).trans z.property
  exact ⟨⟨x.val,(topMap_kernel a x).mp ht⟩,Subtype.ext hx⟩

theorem matrix_injective :
    Function.Injective ((matrix a).comp (read a).ker.subtype) := by
  intro x y h
  have he : read a x.val = read a y.val :=
    (MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm
  exact Subtype.ext (Subtype.ext (Prod.ext he h))

theorem kernelMap_kernel : (kernelMap a).ker = (component a).left.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  let t := (matrix a).comp (read a).ker.subtype
  rw [← (matrix_injective a).eq_iff, map_one]
  rfl

theorem kernel_iso : Nonempty ((read a).ker ≃* image a) := by
  obtain ⟨e⟩ := images_equiv _ _ (kernelMap_kernel a)
  exact ⟨(((MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr
    (kernelMap_surjective a))).trans Subgroup.topEquiv).symm).trans e⟩

def localLinear : LinearRight F (Local a) (part a) where
  act g := (matrix a g⁻¹).toLinearMap
  act_one x := by
    change matrix a (1 : Local a)⁻¹ x = x
    rw [inv_one,map_one]
    rfl
  act_mul g h x := by
    change matrix a (g*h)⁻¹ x = matrix a h⁻¹ (matrix a g⁻¹ x)
    rw [mul_inv_rev,map_mul]
    rfl

theorem localLinear_send (g : stabilizer a) (x : part a) :
    (localLinear a).act (send a g) x = (localAction a).act g x := by
  change matrix a (send a g)⁻¹ x = _
  rw [← map_inv]
  change (localAction a).left g⁻¹ x = _
  rw [LinearRight.left_apply,inv_inv]

theorem localLinear_kernel (g : H) (x : part a) :
    (localLinear a).act (kernelMap a g).val x = (component a).act g x :=
  localLinear_send a (includeKernel a g) x

theorem joint_simple (hs : ρ.Simple) : (localLinear a).Simple := by
  intro U hu
  apply local_simple hs a
  intro g
  rintro _ ⟨x,hx,rfl⟩
  exact hu (send a g) ⟨x,hx,localLinear_send a g x⟩

def localHits (w : G) (x y : V) : Set (Local a) :=
  {g | (localLinear a).act g (column a x) = wanted a w y}

theorem full_preimage (w : G) (x y : V) :
    (send a) ⁻¹' localHits a w x y = hits a w x y := by
  ext g
  exact iff_of_eq (congrArg (· = wanted a w y) (localLinear_send a g _))

end GI.Abelian.Types
