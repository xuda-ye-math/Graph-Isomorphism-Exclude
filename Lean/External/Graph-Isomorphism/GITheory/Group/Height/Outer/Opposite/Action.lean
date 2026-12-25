module

public import GITheory.Group.Height.Outer.Opposite.Basic

@[expose] public section

/-!
# The two local normalizer actions

Restrict an automorphism of an ordered pair to its first subgroup.
It conjugates the induced action of the common normalizer according
to its own restriction to that normalizer. Taking both restrictions
gives an embedding whenever the two subgroups generate.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup GI.Simple

variable {G : Type*} [Group G] (U V : Subgroup G)

def localAction : common U V →* MulAut U :=
  U.normalizerMonoidHom.comp (Subgroup.inclusion (show common U V ≤ normalizer U from inf_le_left))

theorem localAction_apply (h : common U V) (x : U) :
    (localAction U V h x).val = h.val * x.val * h.val⁻¹ := rfl

def localNormalizer : Subgroup (MulAut U) := normalizer (localAction U V).range

def onFirst : pair U V →* MulAut U :=
  restrict (pair U V) U (fun a => ((mem_pair U V _).mp a.property).1)

def onCommon : pair U V →* MulAut (common U V) :=
  restrict (pair U V) (common U V) preserves_common

theorem onFirst_apply (a : pair U V) (x : U) :
    (onFirst U V a x).val = a.val x.val := rfl

theorem onCommon_apply (a : pair U V) (h : common U V) :
    (onCommon U V a h).val = a.val h.val := rfl

theorem intertwines (a : pair U V) (h : common U V) :
    MulAut.conj (onFirst U V a) (localAction U V h) =
      localAction U V (onCommon U V a h) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rw [MulAut.mul_apply,MulAut.mul_apply,onFirst_apply,localAction_apply,
    localAction_apply,onCommon_apply,onFirst_apply,map_mul,map_mul,map_inv]

theorem preserves_local (a : pair U V) : onFirst U V a ∈ localNormalizer U V := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  ext e
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨_,(intertwines U V a h).symm⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨k,rfl⟩ := (onCommon U V a).surjective h
    exact ⟨_,⟨k,rfl⟩,intertwines U V a k⟩

def projection : pair U V →* localNormalizer U V :=
  (onFirst U V).codRestrict _ (preserves_local U V)

def exchange : pair U V ≃* pair V U := MulEquiv.subgroupCongr (inf_comm _ _)

def coordinates : pair U V →* localNormalizer U V × localNormalizer V U :=
  (projection U V).prod ((projection V U).comp (exchange U V).toMonoidHom)

theorem left_apply (a : pair U V) (x : U) :
    ((coordinates U V a).1.val x).val = a.val x.val := rfl

theorem right_apply (a : pair U V) (x : V) :
    ((coordinates U V a).2.val x).val = a.val x.val := rfl

variable {U V}

theorem coordinates_injective (gen : U ⊔ V = ⊤) : Function.Injective (coordinates U V) := by
  intro a b h
  let L := a.val.toMonoidHom.eqLocus b.val.toMonoidHom
  have hu : U ≤ L := fun x hx => congrArg
    (fun e : localNormalizer U V × localNormalizer V U => (e.1.val ⟨x,hx⟩).val) h
  have hv : V ≤ L := fun x hx => congrArg
    (fun e : localNormalizer U V × localNormalizer V U => (e.2.val ⟨x,hx⟩).val) h
  have hl : L = ⊤ := top_unique (gen ▸ sup_le hu hv)
  exact Subtype.ext (MulEquiv.ext fun x => show x ∈ L from hl.symm ▸ mem_top x)

theorem outer_section (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V) :
    IsSection (localNormalizer U V × localNormalizer V U) (Outer G) :=
  IsSection.of_maps _ (coordinates_injective gen) _ (project_onto norm)

end GI.Height.OuterBudget.Opposite
