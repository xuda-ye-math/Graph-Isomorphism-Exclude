module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualCoverScript

@[expose] public section

/-! # Exact transporter search along a measured transversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.Position.Batches.Mixed GI.FiniteAlgebra.Dispatch GI.RAM.Auxiliary.SingleExponential.Double
namespace Response
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (p : ∀ i, G i →* Perm (n i)) (K : ∀ i, Subgroup (G i)) (l : ∀ i, List (G i))
variable (hp : ∀ i, Function.Injective (p i)) (hn : Num Γ n)
  (rs : PermList Γ (fun i => (l i).map (p i)))
variable {c : α → Control} {w m : α → ℕ} {f : α → Policy}

include hp hn rs in
theorem cover {A : ∀ i, Set (G i)} (hc : ∀ i, Covers (K i) (l i))
    (cl : ∀ i, TernaryClosed (A i))
    (call : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => p (e i) (g i)) →
        Response Δ (c ∘ e) (w ∘ e) (f ∘ e) (m ∘ e)
          (fun i => (p (e i)).comp (K (e i)).subtype)
          (fun i => shifted (K (e i)) (A (e i)) (g i))) :
    Response Γ c w f (fun i => (l i).length * m i) p A := by
  have inc : Inclusion Γ (letters p Γ) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨s,r,u,h⟩ := call inc Sigma.snd (Word.input (letters p Γ) none)
  let q := fun i (g : G i) => (r ⟨i,g⟩).val
  obtain ⟨t,z,ht⟩ := script p K l hn rs (c := c) (w := w) (m := m) (f := f)
    (r := q) (s := fun i g => s ⟨i,g⟩) u (fun i g => h ⟨i,g⟩)
  let out := fun i => merge (K i) (l i) (q i)
  have ans : ∀ i, answers (out i) = A i :=
    fun i => union (K i) (A i) (l i) (q i) (hc i) (cl i) (fun g => (r ⟨i,g⟩).property)
  let Ω := Γ.adjoin (bundle p K l q)
  have b : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  refine ⟨t,fun i => ⟨out i,ans i⟩,Cascade.after z ?_,ht⟩
  exact readMerge p K l hp (hn.weaken b) (Word.weaken rs b) q (Word.input Ω none)

end Response
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
