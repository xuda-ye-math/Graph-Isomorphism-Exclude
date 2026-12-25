module

public import GIReduce.Auxiliary.Residue.Commutant

@[expose] public section

/-!
# First quotient algorithm

Relation tests come first. On the universal branch compute the radical
of the generated source. A zero radical permits the simultaneous color
test. A nonzero radical supplies both subspaces for a strict restart.
The label sets in the answer refer to the input right multipliers.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

structure Obstacle (n : ℕ) where
  left : List M
  right : List M
  first : left.length ≤ n*n*n
  second : right.length ≤ n*n*n
  proper : ∃ x ∈ rowSpan F left, ∃ y : M, x*y ∉ rowSpan F left
  required : ∀ g : G × H, ∀ p v : Mˣ, E.allows g.1 p → B.allows g.2 v → p = v*u →
    (rowSpan F left).map (LinearMap.mulRight F p.val) = rowSpan F right

inductive Result (n s : ℕ) where
  | full (solutions : ∀ g, E.equation B u g)
  | proper (z : Restriction (E.equation B u) s)
  | smaller (z : E.Obstacle B u n)

variable [Finite M] [IsSemisimpleRing M] [IsSemisimpleRing E.coeff] [IsSemisimpleRing B.coeff]
   [Finite F] [DecidableEq F] {p k n s m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
   (L : Access (G × H) s) (d : Basis (Fin k) (ZMod p) F) (w : Basis (Fin n) F M)

open Radical

def obstacle (z : (E.rule B u).Certificate (n*n))
    (ls : List (E.rule B u).subject) (hl : ls.length ≤ n*n)
    (hr : rowSpan F ls = (Ring.jacobson (E.rule B u).subject).restrictScalars F)
    (hne : Ring.jacobson (E.rule B u).subject ≠ ⊥) : E.Obstacle B u n := by
  have h₁ := image_span _ w hr
  have h₂ : rowSpan F (output w ls z.finalMap) = space (E.rule B u).target := by
    obtain ⟨v,hv,_⟩ := z.unique 1
    exact output_span _ _ _ v (z.fixed hv) hr
  refine ⟨images _ w ls,output w ls z.finalMap,?_,?_,?_,?_⟩
  · exact (Radical.length _ w ls).le.trans (Nat.mul_le_mul_right _ hl)
  · exact (output_length w ls z.finalMap).le.trans (Nat.mul_le_mul_right _ hl)
  · rw [h₁]; exact E.not_right B u hne
  · rw [h₁,h₂]
    exact fun g _ _ hp hv he => forced (g := g) hp hv he

def finish (z : (E.rule B u).Certificate (n*n)) : E.Result B u n s := by
  have : Finite (End F M) := Module.finite_of_finite F
  let a := z.basisOf
  let := a.equivFun.injective.decidableEq
  let ls := Radical.basis _ d a
  have h := Radical.correct _ d a
  by_cases hz : ls.all (fun t => decide (t = 0)) = true
  · have := semisimple_of_zero ((Radical.zero ls h.2).mp hz)
    exact match z.implement L d w w with
    | .full h => .full fun g => (E.spatial_iff B u g).mp (h g)
    | .proper r => .proper (r.weaken fun g => (E.spatial_iff B u g).mpr)
  · exact .smaller (E.obstacle B u w z ls (h.1.trans z.small) h.2 ((Radical.zero ls h.2).not.mp hz))

def first (a : Basis (Fin m) F E.coeff) (b : Basis (Fin l) F B.coeff) : E.Result B u n s :=
  let c := w.end.reindex finProdFinEquiv
  match (E.rule B u).certify L d c c (E.coordinates B w a b).2 (E.unital B u) with
  | .inl r => .proper (r.weaken fun g h => ((E.spatial_iff B u g).mpr h).coherent)
  | .inr z => E.finish B u L d w z

end Family

end GI.Auxiliary.Residue
