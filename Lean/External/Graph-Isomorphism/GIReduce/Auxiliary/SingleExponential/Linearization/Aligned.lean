module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Setup

@[expose] public section

/-!
# Aligned inputs with a fixed layer ground

The two basis blocks and the residue basis determine the whole
ambient matrix algebra and its finiteness certificate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.Radical.Layer.Lifts

open GI.Position.Batches GI.FiniteAlgebra
open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.SingleExponential.Refinement
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

variable {F M G : Type*} [Field F] [Finite F] [Ring M] [Algebra F M] [Group G] [Finite M]
    {L : Layer F M} (S : L.Lifts G) (s : L.Section) (y : L.V)
    (hy : L.linear y = L.delta) (t : L.Target)
    [DecidableEq F] (clear : IsSemisimpleRing L.base)
    {n m l : ℕ} (c : Basis (Fin m) F L.base)
    (v : Basis (Fin n) F L.V) (w : Basis (Fin l) F (W M))
    {E B : Family F G M} {z : Mˣ}

def aligned (o : E.Origin B z L.before)
    (e : E.coeff = L.first) (b : B.coeff = L.second) (ht : t.u = o.target)
    (valid : ∀ a g, E.allows a (L.P g) → B.allows a (L.B g) → S.valid a g) :
    let _ := s.finite c v w
    State (s.setup c v w y clear) {a | S.exact t a} (original E B z) :=
  let _ := clear
  let _ := s.finite c v w
  S.state s y hy t (productBasis c v) c w o e b ht valid

end GI.Auxiliary.Radical.Layer.Lifts
