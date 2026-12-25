module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Seed
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Higher

@[expose] public section

/-!
# Combining an arbitrary representation with its two displays
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement

open GI.Auxiliary.SingleExponential.Linearization
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
open LinearizationRAM

namespace Equation

variable (k : Equation) (r : k.Ready)
    {G : Type} [Group G]
    {M : Type} [Ring M] [Algebra k.F M] [Finite M] {L : Layer k.F M}
    (s : L.Section) (c : IndexedBasis k.F L.base)
    (v : IndexedBasis k.F L.V) (w : IndexedBasis k.F (W M))
    (S : L.Lifts G) (y : L.V) (hy : L.linear y = L.delta) (t : L.Target)
    (clear : IsSemisimpleRing L.base)
    (E B : Family k.F G M) (z : Mˣ)
    (o : E.Origin B z L.before)
    (e : E.coeff = L.first) (b : B.coeff = L.second) (ht : t.u = o.target)
    (valid : ∀ a g, E.allows a (L.P g) → B.allows a (L.B g) → S.valid a g)
    (fw : Finite (W M)) (ss : IsSemisimpleRing (W M))
    (cut : Cut k.F (original E B z) → k.Obstacle (k.asCurrent r))
    (size : (s.setup c.2 v.2 w.2 y clear).space.1 ≤ k.t)
    (room : (s.setup c.2 v.2 w.2 y clear).ambient.1 ≤ k.t^4)
    (width : w.1 ≤ k.t)

def withMatrices : Seed k r G :=
  Seed.fromState k r (S.aligned s y hy t clear c.2 v.2 w.2 o e b ht valid)
    fw ss size room width cut

end Equation

namespace RecordView

variable {α : Type} {Γ : Formula.Context α} {k : α → Equation}
    {r : ∀ i, (k i).Ready}
    {G : α → Type} [∀ i, Group (G i)]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (k i).F (M i)] [∀ i, Finite (M i)]
    {L : ∀ i, Layer (k i).F (M i)}
    (s : ∀ i, (L i).Section) (c : ∀ i, IndexedBasis (k i).F (L i).base)
    (v : ∀ i, IndexedBasis (k i).F (L i).V)
    (w : ∀ i, IndexedBasis (k i).F (W (M i)))
    (q : ∀ i, List (G i)) (S : ∀ i, (L i).Lifts (G i))
    (y : ∀ i, (L i).V) (hy : ∀ i, (L i).linear (y i) = (L i).delta)
    (t : ∀ i, (L i).Target) (clear : ∀ i, IsSemisimpleRing (L i).base)
    (E B : ∀ i, Family (k i).F (G i) (M i)) (z : ∀ i, (M i)ˣ)
    (o : ∀ i, (E i).Origin (B i) (z i) (L i).before)
    (e : ∀ i, (E i).coeff = (L i).first) (b : ∀ i, (B i).coeff = (L i).second)
    (ht : ∀ i, (t i).u = (o i).target)
    (valid : ∀ i a g, (E i).allows a ((L i).P g) → (B i).allows a ((L i).B g) →
      (S i).valid a g)
    (fw : ∀ i, Finite (W (M i))) (ss : ∀ i, IsSemisimpleRing (W (M i)))
    (cut : ∀ i, Cut (k i).F (original (E i) (B i) (z i)) →
      (k i).Obstacle ((k i).asCurrent (r i)))
    (size : ∀ i, ((s i).setup (c i).2 (v i).2 (w i).2 (y i) (clear i)).space.1 ≤ (k i).t)
    (room : ∀ i, ((s i).setup (c i).2 (v i).2 (w i).2 (y i) (clear i)).ambient.1 ≤ (k i).t^4)
    (width : ∀ i, (w i).1 ≤ (k i).t)

theorem displayMatrices
    (fixed : LayerView Γ s (fun i => (c i).2) (fun i => (v i).2) (fun i => (w i).2))
    (negative : Word Γ (fun i => BasisRAM.vector (V := (L i).V) (v i).2 (-(y i))))
    (data : Initial s c v w q S y hy t clear o e b ht valid Γ)
    (expose : ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
      ∀ u : ∀ i, Cut (k (g i)).F (original (E (g i)) (B (g i)) (z (g i))),
        RefinementRAM.Rows Δ (fun i => w (g i)) u →
        Exposed Δ (k ∘ g) (fun i => (k (g i)).asCurrent (r (g i)))
          (fun i => cut (g i) (u i))) :
    Seed.Display Γ q (fun i => (k i).withMatrices (r i) (s i) (c i) (v i) (w i)
      (S i) (y i) (hy i) (t i) (clear i) (E i) (B i) (z i) (o i) (e i) (b i)
      (ht i) (valid i) (fw i) (ss i) (cut i) (size i) (room i) (width i)) where
  base := LayerView.fixed c v w fixed y negative clear
  data := data.current
  expose := expose

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
