module

public import Isomorphism.SingleExponential.Auxiliary.History.Quotient

@[expose] public section

/-!
# A displayed obstruction in any quotient

The same presentation is used for residue constraints and
for constraints on a higher layer. The map and both lists use
the chosen quotient basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

structure Obstacle (k : Equation) (x : k.Current) where
  W : Type
  [ring : Ring W]
  [algebra : Algebra k.F W]
  π : x.1 →ₐ[k.F] W
  onto : Function.Surjective π
  b : IndexedBasis k.F W
  l : List W
  s : List W
  proper : ∃ a ∈ rowSpan k.F l, ∃ y : W, a * y ∉ rowSpan k.F l
  necessary : x.2.Necessary π (rowSpan k.F l) (rowSpan k.F s)

namespace Obstacle

attribute [instance] ring algebra

variable {k : Equation} {x : k.Current} (o : k.Obstacle x)

abbrev cut := k.force x o.π o.onto o.b.2 o.l o.s o.proper o.necessary

def result := x.2.descend o.π k.d o.onto (axes o.b.2) o.l o.s o.proper o.necessary

theorem exact : o.cut.restart = o.result := rfl

end Obstacle
end Equation

structure Exposed {α : Type} (Γ : Formula.Context α) (k : α → Equation)
    (x : ∀ i, (k i).Current) (o : ∀ i, (k i).Obstacle (x i)) : Prop where
  map : Map Γ (fun i => ((k i).basis (x i)).2) (fun i => (o i).b.2)
    (fun i => (o i).π.toLinearMap)
  first : Word Γ (fun i => matrix (o i).b.2 (o i).l)
  second : Word Γ (fun i => matrix (o i).b.2 (o i).s)

namespace Exposed

variable {α : Type} {Γ : Formula.Context α} {k : α → Equation} {x : ∀ i, (k i).Current}
    {o : ∀ i, (k i).Obstacle (x i)} (h : Exposed Γ k x o) (d : Chart Γ k x)
include h d

theorem firstRows : Word Γ (fun i => matrix (k i).f.common (o i).cut.l) :=
  d.preimage (fun i => (o i).π) _ h.map _ h.first

theorem secondRows : Word Γ (fun i => matrix (k i).f.common (o i).cut.m) :=
  d.preimage (fun i => (o i).π) _ h.map _ h.second

end Exposed

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
