module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Pairs

@[expose] public section

/-!
# Recovering linearity over the native commutant field

Scalar equations do not require a nonempty slot family. They express
linearity over the field itself by testing its ordered prime basis.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    (w : Route C.activePerm)

variable {C w} {T : End (ZMod p) N.V} (h : C.independentEquations w T)

include h in
theorem independentEquations.scalar (a : N.powerBase.K) (v : N.V) :
    T (a • v) = a • T v := by
  have ha : a ∈ Submodule.span (ZMod p) (Set.range C.scalarBasis) := by
    rw [C.scalarBasis.span_eq]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [C.scalarBasis_apply,C.scalarBasis_apply]
    exact LinearMap.congr_fun (h.scalars i) v
  | zero => rw [zero_smul,zero_smul,map_zero]
  | add x y _ _ hx hy => rw [add_smul,add_smul,map_add,hx,hy]
  | smul c x _ hx => rw [smul_assoc,smul_assoc,map_smul,hx]

def independentEquations.linear (h : C.independentEquations w T) : End N.powerBase.K N.V where
  toFun := T
  map_add' := map_add T
  map_smul' a v := h.scalar a v

theorem independentEquations.restrict (h : C.independentEquations w T) :
    h.linear.restrictScalars (ZMod p) = T := rfl

theorem independentEquations.nonzero (h : C.independentEquations w T) (hn : T ≠ 0) :
    h.linear ≠ 0 := fun e => hn (LinearMap.ext fun v => LinearMap.congr_fun e v)

include C in
omit [DecidableEq P] in
theorem native_scalar_rows (A : End N.powerBase.K N.V) (i : Fin N.scalarDegree) :
    A.restrictScalars (ZMod p) * (N.scalarOperators i).val =
      (N.scalarOperators i).val * A.restrictScalars (ZMod p) := by
  apply LinearMap.ext
  intro v
  change A ((N.scalarOperators i).val v) = (N.scalarOperators i).val (A v)
  rw [← C.scalarBasis_apply,← C.scalarBasis_apply,map_smul]

end GI.Vector.Affine.Frame.Chief

