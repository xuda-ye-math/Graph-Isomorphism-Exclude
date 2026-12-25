module

public import GIReduce.Auxiliary.Projection.Specified

@[expose] public section

/-!
# Two specified permutation labels

Apply the second permutation first. Commutation converts the remaining
problem to the fixed-side test, with the original coefficient algebras.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side

theorem act_mem (A : Side F G V) (g : G) : (A.action g).val ∈ A.operators := by
  have he := A.mat_mem (g,1)
  simpa [eval,extend] using he

variable (h : Cross A.operators B.operators)
variable {p k m n r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F A.coeff) (e : Basis (Fin r) F B.coeff)
  (x y : V) (g : G) (l : H)

omit [DecidableEq F] in
include h in
theorem rearrange (u : A.coeffˣ) (v : B.coeffˣ) :
    push (push x (A.matrix (g,u))) (B.matrix (l,v)) =
      push (push (push x (B.action l)) (A.matrix (g,u))) (extend v) := by
  rw [B.eval,push_mul,swap (h _ (A.mat_mem _) _ (B.act_mem _))]

omit [DecidableEq F] in
include h in
theorem reduce_pair : (g,l) ∈ A.solutions B x y ↔
    g ∈ A.question B.coeff (push x (B.action l)) y := by
  simp only [solutions,question,Set.mem_ofPred_eq,rearrange h]

def request := specified d b a e (push x (B.action l)) y g

include h in
theorem request_iff : (request d b a e x y g l).isSome ↔ (g,l) ∈ A.solutions B x y := by
  have he : Cross A.operators B.coeff := h.mono (Set.Subset.refl _) (fun _ hb => B.coeff_mem hb)
  rw [request,specified_iff _ _ _ _ _ _ _ he,reduce_pair h]

include h in
theorem request_some {t : A.coeffˣ × B.coeffˣ} (ht : request d b a e x y g l = some t) :
    push (push x (A.matrix (g,t.1))) (B.matrix (l,t.2)) = y := by
  rw [rearrange h]
  exact specified_some _ _ _ _ _ _ _ ht

end Side

end GI.Auxiliary.Projection
