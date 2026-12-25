module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Ground
public import GITheory.Auxiliary.SingleExponential.Refinement.Alignment

@[expose] public section

/-!
# Initial state for an aligned higher comparison

Both copies of the family start from the same matrices of matched
lifts. Their two offsets restore the residue of the first original
identity witness. The target belongs to the fixed charged image.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.Radical.Layer.Lifts

open GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Common
open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.SingleExponential.Refinement
open GI.Auxiliary.SingleExponential.Components
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Finite M]
    {L : Layer F M} (S : L.Lifts G) (s : L.Section) (y : L.V)
    (hy : L.linear y = L.delta) (t : L.Target)
    [DecidableEq F] [IsSemisimpleRing L.base] [Finite s.augmented.ambient]
    {n m l : ℕ} (u : Basis (Fin n) F (↥L.base × L.V)) (c : Basis (Fin m) F L.base)
    (w : Basis (Fin l) F (W M))

variable {E B : Family F G M} {z : Mˣ}

def state (o : E.Origin B z L.before)
    (e : E.coeff = L.first) (b : B.coeff = L.second) (ht : t.u = o.target)
    (valid : ∀ a g, E.allows a (L.P g) → B.allows a (L.B g) → S.valid a g) :
    State (s.augmented.ground u c w (1,-y)) {a | S.exact t a} (original E B z) where
  P := (S.over s y hy).family
  R := (S.over s y hy).family
  invariant := (S.over s y hy).invariant
  y := ⟨targetMatrix s y t,⟨(1,t.moved y),rfl⟩⟩
  exact := Set.ext (fun a => S.matrix_exact s y hy t a)
  link := higher S t o s y hy e b ht valid
  right := rfl
  left := rfl
  a := s.augmented.coefficients c
  b := s.augmented.coefficients c

end GI.Auxiliary.Radical.Layer.Lifts
