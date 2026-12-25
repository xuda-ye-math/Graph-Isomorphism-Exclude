module

public import GIReduce.LogSquared.Positions.TreePassiveCoset

@[expose] public section

/-!
# One strict-gap request on a separated candidate with arbitrary passive action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S I : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)
    (c : GeneratorCoset S) (hc : mixedSet R.action C x y ⊆ c.solutions)
    [Fintype I] (A : Named (listGroup c.generators) I)
    (t : ℕ) [DecidableEq S] {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (D : Service.Domain S X)
    (ρ : RightAction (listGroup c.generators) Y) (ys : List Y) (hy : ∀ y, y ∈ ys)


variable [fv : ∀ i, Fintype ((A.onGroup (ρ.toPerm.ker).subtype).V i)] [dv : ∀ i, DecidableEq ((A.onGroup (ρ.toPerm.ker).subtype).V i)]
    [fc : ∀ i, Fintype ((A.onGroup (ρ.toPerm.ker).subtype).covectors i)]
    [dc : ∀ i, DecidableEq ((A.onGroup (ρ.toPerm.ker).subtype).covectors i)]
    [DecidableEq (Subgroup (listGroup c.generators))]
    (pick : GI.Supplement.Chooser (join A ρ.toPerm.ker t))
    (he : Separated R x c A ρ.toPerm.ker t)

include hc he a hy in
def residualPlan : Query (Answer A ρ.toPerm.ker t (Chart.residualSet R x y c)) (Stack.Reply (mixedSet R.action C x y)) := by
  let _ : Finite S := Finite.of_injective _ D.faithful
  let hs := silent_eq (D.restrict (listGroup c.generators)) ρ ys hy (Service.fullList _ c.generators rfl) (Service.fullList_eq _ _ rfl)
  refine Query.bind (@solve _ _ _ _ A ρ.toPerm.ker t X _ _ _
    (D.restrict (listGroup c.generators)) fv dv fc dc _ _ pick _ hs
    (Chart.residualSet R x y c) (invariant R a x y c A ρ.toPerm.ker t he)) ?_
  exact fun q => .done (restore R x y c hc q)

include hc he a hy in
theorem finish_count (g : ∀ j, Answer A ρ.toPerm.ker t (Chart.residualSet R x y c) j) :
    (residualPlan R a x y c hc A t D ρ ys hy pick he).requests g =
      [(select A ρ.toPerm.ker t (D.restrict (listGroup c.generators)) pick).val] := rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

