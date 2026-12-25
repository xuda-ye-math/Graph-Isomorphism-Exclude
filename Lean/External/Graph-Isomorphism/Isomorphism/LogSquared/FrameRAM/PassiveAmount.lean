module

public import Isomorphism.LogSquared.FrameRAM.PassiveCut

@[expose] public section

/-! # The active index of every changed panel is controlled by its second score -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open Profile.Layout DualAxis
variable {r W u : α → ℕ}

def Profile.amount (s : Profile) := ∑ i, s.P.u i

theorem Profile.Restricts.amount {s t : Profile} (e : s.Restricts t) : t.amount = s.amount := by
  obtain ⟨_,_,rfl⟩ := e
  rfl

theorem Profile.Deletes.amount {s t : Profile} (e : s.Deletes t) : t.amount ≤ s.amount := by
  obtain ⟨B,_,_,rfl⟩ := e
  change (∑ i, rest B s.P.u i) ≤ ∑ i, s.P.u i
  rw [rest_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem terminal {a : α → Node} (f : SmallService Γ r W u)
    (hr : ∀ i, 0 < r i) {cap : α → ℕ} (b : Num Γ cap)
    (hc : ∀ i, 2^(65*u i) ≤ cap i)
    (family : ∀ i, InLevel (r i) (W i) (u i) (a i).profile)
    (order : ∀ i, (a i).profile.amount ≤ 65*u i)
    (h : Equipped Γ a) : Solved Γ a :=
  f.cut hr b (fun i => (residual_index (a i)).trans
    ((Nat.pow_le_pow_right (by decide) (order i)).trans (hc i))) (fun i => (family i).2) h

end Node

open DualAxis
namespace PassiveLayout
variable {p r s W w u d : ℕ} [Fact p.Prime] {Z V : Type} [Fintype Z]
    (l : Level p r w u Z V (levelLimit r w * d)) (hr : highThreshold ≤ r)
    (hs : s ≤ 2^r) (hW : W ≤ s*r) (hw : w ≤ W)
    [DecidableEq l.I] [∀ i, DecidableEq (l.T i)] [∀ o, Fintype (l.B o).G]
    (i : l.round.index)

theorem arrival_amount (degree : ℕ) :
    (destination l hr hs hW hw i degree).amount ≤ 65*u := by
  change fullAmount l.pieces ≤ 65*u
  apply (full_amount_le _).trans
  rw [← child_square l.pieces (l.round.task i)]
  exact Nat.mul_le_mul_left _ (l.valid i).2.2.2.1

theorem arrival_level [Nonempty Z] [Subsingleton Z] (degree : ℕ) :
    Node.InLevel r W u (destination l hr hs hW hw i degree) :=
  ⟨rfl,arrival_single l hr hs hW hw i degree⟩

end PassiveLayout

end GI.LogSquared.FrameRAM
end
