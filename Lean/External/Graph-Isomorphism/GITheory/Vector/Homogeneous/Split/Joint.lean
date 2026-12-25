module

public import GITheory.Vector.Homogeneous.Split.Restriction
public import GITheory.Abelian.Types.Available

@[expose] public section

/-!
# Joint image of a block stabilizer

The stabilizer acts on its own block and maps to the original top.
Their joint image is the group of the child. Its kernel over the top
is precisely the image of the stabilizer inside the original kernel.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace System

variable (S : System ρ K I) {Q : Type} [Group Q] (p : Types.Projection K Q) (i : I)

abbrev L := S.τ.stabilizer i
abbrev Ki := (S.τ.comap K.subtype).stabilizer i

def includeK : S.Ki i →* S.L i :=
  (K.subtype.comp (S.Ki i).subtype).codRestrict (S.L i) (fun u => u.property)

def joint := (p.π.comp (S.L i).subtype).prod (S.blockAction i).left
abbrev Local := (S.joint p i).range
abbrev send := (S.joint p i).rangeRestrict

def read : S.Local p i →* Q :=
  (MonoidHom.fst _ _).comp (S.Local p i).subtype

def matrix : S.Local p i →* (S.W i ≃ₗ[F] S.W i) :=
  (MonoidHom.snd _ _).comp (S.Local p i).subtype

theorem read_send (u : S.L i) : S.read p i (S.send p i u) = p.π u.val := rfl

theorem matrix_send (u : S.L i) :
    S.matrix p i (S.send p i u) = (S.blockAction i).left u := rfl

theorem read_onto (D : Model ρ K) : Function.Surjective (S.read p i) := by
  intro y
  let g := p.lift y
  obtain ⟨k,hk⟩ := D.transitive S (S.τ.act i g) i
  have hx : g * k.val ∈ S.L i := by
    change S.τ.act i (g*k.val) = i
    rw [RightAction.act_mul]
    exact hk
  refine ⟨S.send p i ⟨_,hx⟩,?_⟩
  rw [S.read_send,Subgroup.coe_mk,map_mul,(p.maps_one k.val).mpr k.property,mul_one]
  exact p.right_inv y

abbrev J := (S.read p i).ker

def kernelMap : S.Ki i →* S.J p i :=
  ((S.send p i).comp (S.includeK i)).codRestrict _ (fun u =>
    (p.maps_one _).mpr u.val.property)

theorem kernelMap_onto : Function.Surjective (S.kernelMap p i) := by
  intro x
  obtain ⟨g,hg⟩ := (S.joint p i).rangeRestrict_surjective x.val
  have ht : p.π g.val = 1 := (congrArg (S.read p i) hg).trans x.property
  exact ⟨⟨⟨g.val,(p.maps_one _).mp ht⟩,g.property⟩,Subtype.ext hg⟩

theorem matrix_injective : Function.Injective ((S.matrix p i).comp (S.J p i).subtype) := by
  intro x y he
  have ht : S.read p i x.val = S.read p i y.val :=
    (MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm
  exact Subtype.ext (Subtype.ext (Prod.ext ht he))

def localLinear : LinearRight F (S.Local p i) (S.W i) where
  act u := (S.matrix p i u⁻¹).toLinearMap
  act_one x := by
    change S.matrix p i (1 : S.Local p i)⁻¹ x = x
    rw [inv_one,map_one]
    rfl
  act_mul g h x := by
    change S.matrix p i (g*h)⁻¹ x = S.matrix p i h⁻¹ (S.matrix p i g⁻¹ x)
    rw [mul_inv_rev,map_mul]
    rfl

theorem localLinear_send (g : S.L i) (x : S.W i) :
    (S.localLinear p i).act (S.send p i g) x = (S.blockAction i).act g x := by
  change S.matrix p i (S.send p i g)⁻¹ x = _
  rw [← map_inv,S.matrix_send,LinearRight.left_apply,inv_inv]

theorem localLinear_kernel (k : S.Ki i) (x : S.W i) :
    ((S.localLinear p i).act (S.kernelMap p i k).val x).val = ρ.act k.val.val x.val :=
  congrArg Subtype.val (S.localLinear_send p i (S.includeK i k) x)

theorem kernel_one (k : S.Ki i) :
    S.kernelMap p i k = 1 ↔ ∀ x, (S.localLinear p i).act (S.kernelMap p i k).val x = x := by
  constructor
  · intro h x
    rw [h]
    exact (S.localLinear p i).act_one x
  intro h
  apply inv_eq_one.mp
  apply S.matrix_injective p i
  rw [map_one]
  exact LinearEquiv.ext h

theorem kernel_section : IsSection K (S.J p i) :=
  ⟨S.Ki i,S.kernelMap p i,S.kernelMap_onto p i⟩

end System
end GI.Vector.Homogeneous.Split
