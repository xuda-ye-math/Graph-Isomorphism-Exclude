module

public import GIReduce.Auxiliary.Common.Shrink

@[expose] public section

/-!
# A strict restart with both spans restored

The index of each restored record is a subalgebra of the stabilizer,
so the original strict drop survives all simultaneous history updates.
A failure at either stage ends the descent immediately.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} {n t : ℕ} (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t)
    (T : Set (G × H))

variable [Finite M]
namespace Record

variable {f g T} {C : Subalgebra F M} (z : Record f g T C)

inductive Restart (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H))
    (C : Subalgebra F M)
  | empty (proof : T = ∅)
  | proper (bad : Failure A B R.x T n)
  | smaller (data : Ready f g T) (lt : data.1 < C)

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def Descent.finish (r : Descent f g T C) : Restart f g T C := by
  cases r with
  | empty he => exact .empty he
  | proper bad => exact .proper bad
  | smaller D h r =>
    match (r.solve d).answer with
    | .inl bad => exact .proper bad
    | .inr v => exact .smaller v.val (lt_of_le_of_lt v.property h)

omit [Finite M] [DecidableEq F] [Finite (RowEnd F V)] in
theorem dim_drop [Module.Finite F M] {D : Subalgebra F M} (hd : D < C) :
    finrank F D < finrank F C := by
  rw [← Subalgebra.finrank_toSubmodule D, ← Subalgebra.finrank_toSubmodule C]
  exact Submodule.finrank_lt_finrank_of_lt
    (show D.toSubmodule < C.toSubmodule from lt_of_le_not_ge hd.le (fun h => hd.not_ge h))

end Record

end Regular

end GI.Auxiliary.Common
