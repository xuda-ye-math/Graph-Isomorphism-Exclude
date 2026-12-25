module

public import GIReduce.Bound.Ordinary.Elementary.Reply

@[expose] public section

/-!
# Descending with a sound quotient coset

An incomplete upper response still defines a legitimate lower equation.
Restoring its fiber gives the precise intersection with the reported
upper coset. Completeness is needed only to identify that intersection
with the full answer.
-/

namespace GI.Vector.Affine.Job

open GI.FiniteAlgebra Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
  {N : Frame.{0,0} p P d} (x : Job N) (C : N.Cut) (b : GeneratorCoset N.G)
  (h : (x.quotient C).Valid b)

include h

theorem checked_offset : x.offset b.rep ∈ C.U := by
  have hd : x.target - x.f b.rep ∈ C.U := (Submodule.Quotient.eq C.U).mp (Eq.symm h.1)
  exact (C.stable b.rep⁻¹).le ⟨_,hd,rfl⟩

theorem checked_generator (g : listGroup b.generators) : x.f g.val ∈ C.U := by
  have hk : listGroup b.generators ≤
      C.upper.action.cocycleKernel (x.quotient C).f (x.quotient C).cocycle :=
    (Subgroup.closure_le _).mpr fun a ha => h.2 a ha
  exact (Submodule.Quotient.mk_eq_zero C.U).mp (hk g.property)

def checkedResidual : Job (C.lower.restrict b.generators) where
  f g := ⟨x.f g.val,x.checked_generator C b h g⟩
  cocycle g k := Subtype.ext (x.cocycle g.val k.val)
  target := ⟨x.offset b.rep,x.checked_offset C b h⟩

theorem checked_iff : (x.checkedResidual C b h).solutions =
    {g : listGroup b.generators | g.val*b.rep ∈ x.solutions} := by
  ext g
  exact Subtype.ext_iff.trans (x.offset_iff _ _)

omit h in
def liftClipped (r : (C.lower.restrict b.generators).Clipped) : N.Clipped where
  data := Dispatch.Result.shift (listGroup b.generators).subtype b.rep r.data
  short _ hz := by
    obtain ⟨z,hu,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact (List.length_map _).le.trans (r.short z hu)

theorem restored_intersection (r : (C.lower.restrict b.generators).Clipped)
    (hr : (x.checkedResidual C b h).Exact r) :
    answers (liftClipped C b r).data = x.solutions ∩ b.solutions := by
  unfold Exact at hr
  erw [liftClipped,Dispatch.Result.shift_exact,hr,x.checked_iff C b h,Dispatch.Result.shifted_hits]
  rfl

theorem restored_exact (hb : b.solutions = (x.quotient C).solutions)
    (r : (C.lower.restrict b.generators).Clipped) (hr : (x.checkedResidual C b h).Exact r) :
    x.Exact (liftClipped C b r) := by
  rw [Exact,x.restored_intersection C b h r hr]
  exact Set.inter_eq_left.mpr (x.subset_first C b hb)

end GI.Vector.Affine.Job
