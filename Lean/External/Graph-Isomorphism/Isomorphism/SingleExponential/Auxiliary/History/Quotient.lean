module

public import Isomorphism.SingleExponential.Auxiliary.History.Motion
public import GIReduce.Auxiliary.Common.Quotient

@[expose] public section

/-!
# Taking a forced cut through an algebra quotient

Compute each preimage by elimination on the current basis. The
output lists are written back in the original common coordinates.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

open Window

variable (k : Equation) (x : k.Current)
variable {W : Type} [Ring W] [Algebra k.F W] {m : ℕ}
    (π : x.1 →ₐ[k.F] W) (onto : Function.Surjective π)
    (b : Basis (Fin m) k.F W) (l r : List W)
    (proper : ∃ a ∈ rowSpan k.F l, ∃ y : W, a * y ∉ rowSpan k.F l)
    (forced : x.2.Necessary π (rowSpan k.F l) (rowSpan k.F r))

def force : k.Forced x where
  l := preRows π k.f.common x.2.rows (axes b) l
  m := preRows π k.f.common x.2.rows (axes b) r
  proper := by
    rw [pre_span]
    exact noninvariant π _ onto proper
  necessary := by
    rw [pre_span,pre_span]
    exact x.2.forced π forced

theorem descend : (k.force x π onto b l r proper forced).restart =
    x.2.descend π k.d onto (axes b) l r proper forced := rfl

end Equation

namespace Chart

variable {α : Type} {Γ : Formula.Context α}
    {k : α → Equation} {x : ∀ i, (k i).Current} (d : Chart Γ k x)
    {W : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (k i).F (W i)] {m : α → ℕ}
    (π : ∀ i, (x i).1 →ₐ[(k i).F] W i)
    (b : ∀ i, Basis (Fin (m i)) (k i).F (W i))
    (p : Map Γ (fun i => ((k i).basis (x i)).2) b (fun i => (π i).toLinearMap))
include d p

theorem preimage (l : ∀ i, List (W i)) (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (k i).f.common
      (Window.preRows (π i) (k i).f.common (x i).2.rows (axes (b i)) (l i))) :=
  d.map.pushRows _ (p.fiber l hl)

end Chart

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
