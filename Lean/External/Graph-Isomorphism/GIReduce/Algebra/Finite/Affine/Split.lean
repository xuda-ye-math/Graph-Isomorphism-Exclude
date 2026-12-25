module

public import GIReduce.Algebra.Finite.Transport.Engine

@[expose] public section

/-!
# Solving a cocycle first on a quotient

If `K w` is the answer on the quotient by U, the cocycle on K takes
values in U. Translate the target by w and solve once on U. Appending
w to the second representative recovers every solution in the original
group, including the kernel of its linear action.
-/

namespace GI.FiniteAlgebra.Dispatch

open Transport

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

structure Affine (N : Frame.{u,v} p P) where
  f : N.G → N.V
  cocycle : N.action.Cocycle f
  target : N.V

namespace Affine

variable {N : Frame.{u,v} p P} (x : Affine N)

def solutions : Set N.G := {g | x.f g = x.target}

theorem closed : TernaryClosed x.solutions := by
  intro g h k hg hh hk
  have he := (N.action.cocycle_fiber x.f x.cocycle h g).mpr
    (Eq.trans hg (Eq.symm hh))
  change x.f (g*h⁻¹*k) = x.target
  rw [x.cocycle,he,map_zero,zero_add]
  exact hk

def offset (w : N.G) : N.V := N.action.act w⁻¹ (x.target - x.f w)

theorem offset_iff (w g : N.G) : x.f g = x.offset w ↔ g*w ∈ x.solutions := by
  change _ ↔ x.f (g*w) = x.target
  rw [x.cocycle,← eq_sub_iff_add_eq]
  exact eq_comm.trans (N.action.vectors.act_eq_iff _ _ w).symm

def restrict (s : List N.G) (w : N.G) : Affine (N.restrict s) where
  f g := x.f g.val
  cocycle g h := x.cocycle g.val h.val
  target := x.offset w

theorem restrict_exact (s : List N.G) (w : N.G) : (x.restrict s w).solutions =
    {g : listGroup s | g.val*w ∈ x.solutions} := Set.ext fun g => x.offset_iff w g.val

variable (C : N.Cut)

def onQuotient : Affine C.upper where
  f g := C.U.mkQ (x.f g)
  cocycle g h := by
    exact (congrArg C.U.mkQ (x.cocycle g h)).trans (map_add _ _ _)
  target := C.U.mkQ x.target

theorem projects : x.solutions ⊆ (x.onQuotient C).solutions :=
  fun _ he => congrArg C.U.mkQ he

variable (b : GeneratorCoset N.G) (hb : b.solutions = (x.onQuotient C).solutions)
include hb

theorem offset_mem : x.offset b.rep ∈ C.U := by
  have hm : b.rep ∈ (x.onQuotient C).solutions := hb ▸ mem_rightSet_self _ _
  have hd : x.target - x.f b.rep ∈ C.U := (Submodule.Quotient.eq C.U).mp (Eq.symm hm)
  exact (C.stable b.rep⁻¹).le ⟨_,hd,rfl⟩

theorem restricted_mem (g : listGroup b.generators) : x.f g.val ∈ C.U := by
  have h₁ : g.val*b.rep ∈ (x.onQuotient C).solutions :=
    hb ▸ (mul_mem_rightSet _ _ _).mpr g.property
  have h₂ : b.rep ∈ (x.onQuotient C).solutions := hb ▸ mem_rightSet_self _ _
  have he := (C.upper.action.cocycle_fiber _ (x.onQuotient C).cocycle
    b.rep (g.val * b.rep)).mpr (Eq.trans h₁ (Eq.symm h₂))
  have he' : g.val*b.rep*b.rep⁻¹ = g.val := mul_inv_cancel_right _ _
  have he := (congrArg (x.onQuotient C).f he').symm.trans he
  exact (Submodule.Quotient.mk_eq_zero C.U).mp he

def residual : Affine (C.lower.restrict b.generators) where
  f g := ⟨x.f g.val,x.restricted_mem C b hb g⟩
  cocycle g h := Subtype.ext (x.cocycle g.val h.val)
  target := ⟨x.offset b.rep,x.offset_mem C b hb⟩

theorem residual_exact : (x.residual C b hb).solutions =
    {g : listGroup b.generators | g.val*b.rep ∈ x.solutions} := by
  ext g
  exact Subtype.ext_iff.trans (x.offset_iff _ _)

theorem subset_first : x.solutions ⊆ b.solutions := fun _ h => hb.symm ▸ x.projects C h

omit hb in
def split (a d : ℕ)
    (low : ∀ R : C.lower.Section, ∀ y : Affine R.frame, Result y.solutions 0 a)
    (high : ∀ R : C.upper.Section, ∀ y : Affine R.frame, Result y.solutions 0 d) :
    Result x.solutions 0 (a+d) := by
  let u := high .all (x.onQuotient C)
  cases hu : u.answer with
  | none =>
    exact ⟨none,Set.eq_empty_of_subset_empty
      (x.projects C |>.trans (u.correct.symm.le.trans (by rw [hu]; exact le_rfl))) |>.symm,
      u.work,u.bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_left d a))⟩
  | some z =>
    have hz : z.solutions = (x.onQuotient C).solutions := by
      have he := u.correct
      rw [hu] at he
      exact he
    let y := x.residual C z hz
    let l := low (.inside z.generators) y
    let r := Result.embed z.rep (l.replace (x.residual_exact C z hz))
    exact r.combine u r.answer
      (r.correct.trans (Set.inter_eq_left.mpr (x.subset_first C z hz))) 0 le_rfl

end Affine
end GI.FiniteAlgebra.Dispatch
