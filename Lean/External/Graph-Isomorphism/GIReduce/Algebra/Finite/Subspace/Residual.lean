module

public import GIReduce.Algebra.Finite.Transport.Conjugate
public import GIReduce.Algebra.Finite.Subspace.Endpoints
public import GIReduce.Algebra.Finite.Affine.Transport

@[expose] public section

/-!
# One affine problem for the remaining subspace condition

After translating and restricting to an endpoint coset, every element
carries the endpoints. In particular the identity shows that they agree.
Conjugating a projection class now gives a displacement cocycle on a
quotient of the operator space of dimension at most the original square.
-/

namespace GI.FiniteAlgebra.Dispatch

open Module Transport

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}

def Frame.Cut.restrict (C : N.Cut) (s : List N.G) : (N.restrict s).Cut where
  rows := C.rows
  stable g := C.stable g.val
  nonzero := C.nonzero
  proper := C.proper

def Affine.point (N : Frame.{u,v} p P) (t w : N.V) : Affine N where
  f g := N.action.act g t - t
  cocycle g h := by simp only [N.action.act_mul,map_sub,sub_add_sub_cancel]
  target := w - t

namespace Rows

variable (x : Rows N) (C : N.Cut)

theorem locked (b : GeneratorCoset N.G) (hb : b.solutions = x.endpoints C) :
    ∀ g, g ∈ (x.restrict b.generators b.rep).endpoints (C.restrict b.generators) := by
  intro g
  have hm : g.val * b.rep ∈ x.endpoints C := hb ▸ (mul_mem_rightSet _ _ _).mpr g.property
  have he := (x.endpoints_iff C _).mp hm
  rw [RightAction.act_mul,RightAction.act_mul,RightAction.act_eq_iff _ _ _ b.rep,
    RightAction.act_eq_iff _ _ _ b.rep,move_inf,move_sup] at he
  apply (endpoints_iff _ _ _).mpr
  change N.action.subspaces.act (x.A ⊓ C.U) g.val = (x.restrict b.generators b.rep).B ⊓ C.U ∧
    N.action.subspaces.act (x.A ⊔ C.U) g.val = (x.restrict b.generators b.rep).B ⊔ C.U
  rw [shifted]
  exact ⟨he.1.symm,he.2.symm⟩

def constraints : List (End (ZMod p) N.V) :=
  windowRows N.coords (x.rs ++ C.rows) (RowSpace.intersect N.coords x.rs C.rows)

abbrev W := rowSpan (ZMod p) (x.constraints C)

theorem constraints_exact : x.W C = window (x.A ⊔ C.U) (x.A ⊓ C.U) := by
  rw [W,constraints,windowRows_exact,RowSpace.intersect_span,rowSpan_append]

variable (h : ∀ g, g ∈ x.endpoints C)
include h

theorem endpoints_equal : x.A ⊓ C.U = x.B ⊓ C.U ∧ x.A ⊔ C.U = x.B ⊔ C.U := by
  have he := (x.endpoints_iff C 1).mp (h 1)
  rwa [RightAction.act_one,RightAction.act_one] at he

theorem stable : N.action.onEnd.Stable (x.W C) := by
  rw [x.constraints_exact]
  apply N.action.window_stable
  · intro g
    exact ((x.endpoints_iff C g).mp (h g)).2.trans (x.endpoints_equal C h).2.symm
  · intro g
    exact ((x.endpoints_iff C g).mp (h g)).1.trans (x.endpoints_equal C h).1.symm

def space : Frame.{u,v} p P :=
  let _ : Finite (End (ZMod p) N.V ⧸ x.W C) := Module.finite_of_finite (ZMod p)
  N.changeVia (N.action.onEnd.quotient (x.W C) (x.stable C h))
    (N.coords.endomorphisms.outside (x.constraints C))
    (N.action.factors_solvable N.solvable _
      (N.action.factors_end_quotient (x.W C) (x.stable C h)))

theorem dimension : (x.space C h).dimension ≤ N.dimension^2 := by
  rw [Frame.dimension_eq,Frame.dimension_eq,pow_two,← finrank_linearMap (ZMod p) (ZMod p) N.V N.V]
  exact Nat.le.intro (x.W C).finrank_quotient_add_finrank

def residual : Affine (x.space C h) :=
  Affine.point _ ((x.W C).mkQ (lift N.coords x.rs C.rows))
    ((x.W C).mkQ (lift N.coords x.ts C.rows))

theorem residual_exact : (x.residual C h).solutions = x.solutions := by
  apply Set.ext (α := N.G)
  intro g
  let T := lift N.coords x.rs C.rows
  let S := lift N.coords x.ts C.rows
  let f := (x.W C).mkQ
  change f (N.action.onEnd.act g T) - f T = f S - f T ↔ N.action.subspaces.act x.A g = x.B
  rw [sub_left_inj,show f (N.action.onEnd.act g T) = f S ↔ _ from Submodule.Quotient.eq (x.W C),
    x.constraints_exact]
  have he := (x.endpoints_iff C g).mp (h g)
  rw [move_inf,move_sup] at he
  have ht : Projects C.U (N.action.subspaces.act x.A g) (N.action.onEnd.act g T) :=
    N.action.move_projection C.stable (lift_correct N.coords x.rs C.rows) g
  have hs : Projects C.U x.B S := lift_correct N.coords x.ts C.rows
  rw [ht.equal_iff hs he.1 he.2,he.1,he.2,(x.endpoints_equal C h).1,(x.endpoints_equal C h).2]

end Rows
end GI.FiniteAlgebra.Dispatch
