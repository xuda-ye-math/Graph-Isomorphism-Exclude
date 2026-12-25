module

public import GIReduce.Auxiliary.SingleExponential.Linearization.State

@[expose] public section

/-!
# Fixed coordinates for a split layer

The two summands have the same order throughout the comparison.
The source is independent of the target alignment.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.Radical.Layer.Section

open GI.Position.Batches GI.FiniteAlgebra
open Module MulOpposite GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.SingleExponential.Refinement
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] [DecidableEq F]
    {L : Layer F M} (s : L.Section) {n m l : ℕ} (c : Basis (Fin m) F L.base)
    (v : Basis (Fin n) F L.V) (w : Basis (Fin l) F (W M))

include c v w in
theorem finite [Finite F] : Finite s.augmented.ambient :=
  s.augmented.finite (productBasis c v) c w

variable (y : L.V) (clear : IsSemisimpleRing L.base)

def setup :=
  let _ := clear
  s.augmented.ground (productBasis c v) c w (1,-y)

theorem setup_space : (s.setup c v w y clear).space.1 = m+n := rfl

theorem setup_matrix : (s.setup c v w y clear).ambient.1 =
    (s.augmented.matrixBasis (productBasis c v) c w).1 := rfl

end GI.Auxiliary.Radical.Layer.Section
