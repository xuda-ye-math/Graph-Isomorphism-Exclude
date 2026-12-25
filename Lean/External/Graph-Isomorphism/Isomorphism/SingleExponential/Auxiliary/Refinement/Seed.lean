module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Force

@[expose] public section

/-!
# Initial coordinates at a balanced equation

Keep the algebraic input independent of the particular expression
for the size of a graph job. The only bound used here is the rank
of the original common algebra.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement

structure Seed (k : Equation) (r : k.Ready) (G : Type) [Group G] where
  O : Type
  [ring : Ring O]
  [alg : Algebra k.F O]
  [finite : Finite O]
  W : Type
  [mul : Ring W]
  [scalar : Algebra k.F W]
  [small : Finite W]
  [simple : IsSemisimpleRing W]
  ground : Ground k.F O W
  T : Set G
  Z : Set Wˣ
  current : GI.Auxiliary.SingleExponential.Refinement.State ground T Z
  size : ground.space.1 ≤ k.t
  room : ground.ambient.1 ≤ k.t^4
  width : ground.residue.1 ≤ k.t
  cut : Cut k.F Z → k.Obstacle (k.asCurrent r)

namespace Seed

attribute [instance] ring alg finite mul scalar small simple

def fromState (k : Equation) (r : k.Ready) {G : Type} [Group G]
    {O W : Type} {ra : Ring O} {aa : Algebra k.F O} {rb : Ring W} {ab : Algebra k.F W}
    {fo : Finite O} {D : Ground k.F O W} {T : Set G} {Z : Set Wˣ}
    (s : GI.Auxiliary.SingleExponential.Refinement.State D T Z)
    (fw : Finite W) (ss : IsSemisimpleRing W)
    (size : D.space.1 ≤ k.t) (room : D.ambient.1 ≤ k.t^4) (width : D.residue.1 ≤ k.t)
    (cut : Cut k.F Z → k.Obstacle (k.asCurrent r)) : Seed k r G where
  O := O
  W := W
  small := fw
  simple := ss
  ground := D
  T := T
  Z := Z
  current := s
  size := size
  room := room
  width := width
  cut := cut

open RefinementRAM

structure Display {α : Type} (Γ : Formula.Context α) {k : α → Equation}
    {r : ∀ i, (k i).Ready} {G : α → Type} [∀ i, Group (G i)] (l : ∀ i, List (G i))
    (s : ∀ i, Seed (k i) (r i) (G i)) : Prop where
  base : Static Γ (fun i => (s i).ground)
  data : Current Γ l (fun i => (s i).current)
  expose : ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ u : ∀ i, Cut (k (g i)).F (s (g i)).Z,
      Rows Δ (fun i => (s (g i)).ground.residue) u →
      Exposed Δ (k ∘ g) (fun i => (k (g i)).asCurrent (r (g i)))
        (fun i => (s (g i)).cut (u i))

end Seed

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
