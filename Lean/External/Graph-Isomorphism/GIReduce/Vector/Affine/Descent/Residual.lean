module

public import GIReduce.Vector.Affine.Descent.Cut
public import GIReduce.Vector.Affine.Translate

@[expose] public section

/-!
# One quotient fiber followed by one residual fiber

The upper representative transports the target into the invariant
submodule. The second question uses the subgroup given by the first
answer. The generators of the second answer lift unchanged in number.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra Transport Module

universe u v w
variable {p d : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P d}

namespace Job

variable (x : Job N) (C : N.Cut)

def quotient : Job C.upper where
  f g := C.U.mkQ (x.f g)
  cocycle g h := (congrArg C.U.mkQ (x.cocycle g h)).trans (map_add _ _ _)
  target := C.U.mkQ x.target

theorem projects : x.solutions ⊆ (x.quotient C).solutions := fun _ h => congrArg C.U.mkQ h

def noQuotient (h : (x.quotient C).solutions = ∅) : x.Reply where
  answer := none
  correct := (Set.eq_empty_of_subset_empty ((x.projects C).trans h.le)).symm
  short _ hu := by contradiction

def offset (r : N.G) := N.action.act r⁻¹ (x.target - x.f r)

theorem offset_iff (u g : N.G) : x.f g = x.offset u ↔ g*u ∈ x.solutions := by
  change _ ↔ x.f (g*u) = x.target
  rw [x.cocycle,← eq_sub_iff_add_eq]
  exact eq_comm.trans (N.action.vectors.act_eq_iff _ _ u).symm

variable (b : GeneratorCoset N.G) (hb : b.solutions = (x.quotient C).solutions)
include hb

theorem offset_mem : x.offset b.rep ∈ C.U := by
  have hm : b.rep ∈ (x.quotient C).solutions := hb ▸ mem_rightSet_self _ _
  have hd : x.target - x.f b.rep ∈ C.U := (Submodule.Quotient.eq C.U).mp (Eq.symm hm)
  exact (C.stable b.rep⁻¹).le ⟨_,hd,rfl⟩

theorem restricted_mem (g : listGroup b.generators) : x.f g.val ∈ C.U := by
  have h₁ : g.val*b.rep ∈ (x.quotient C).solutions :=
    hb ▸ (mul_mem_rightSet _ _ _).mpr g.property
  have h₂ : b.rep ∈ (x.quotient C).solutions := hb ▸ mem_rightSet_self _ _
  have he := (C.upper.action.cocycle_fiber _ (x.quotient C).cocycle
    b.rep (g.val * b.rep)).mpr (Eq.trans h₁ (Eq.symm h₂))
  have he' : g.val*b.rep*b.rep⁻¹ = g.val := mul_inv_cancel_right _ _
  have he := (congrArg (x.quotient C).f he').symm.trans he
  exact (Submodule.Quotient.mk_eq_zero C.U).mp he

def residual : Job (C.lower.restrict b.generators) where
  f g := ⟨x.f g.val,x.restricted_mem C b hb g⟩
  cocycle g h := Subtype.ext (x.cocycle g.val h.val)
  target := ⟨x.offset b.rep,x.offset_mem C b hb⟩

theorem residual_exact : (x.residual C b hb).solutions =
    {g : listGroup b.generators | g.val*b.rep ∈ x.solutions} := by
  ext g
  exact Subtype.ext_iff.trans (x.offset_iff _ _)

theorem subset_first : x.solutions ⊆ b.solutions := (x.projects C).trans hb.ge

def restore (l : (x.residual C b hb).Reply) : x.Reply where
  answer := Dispatch.Result.shift (listGroup b.generators).subtype b.rep l.answer
  correct := by
    erw [Dispatch.Result.shift_exact,l.correct,x.residual_exact,Dispatch.Result.shifted_hits]
    exact Set.inter_eq_left.mpr (x.subset_first C b hb)
  short _ hu := by
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact (List.length_map _).le.trans (l.short z hz)

end Job
end GI.Vector.Affine
