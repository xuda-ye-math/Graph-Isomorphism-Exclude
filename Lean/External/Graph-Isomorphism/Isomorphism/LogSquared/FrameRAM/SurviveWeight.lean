module

public import Isomorphism.LogSquared.FrameRAM.SurviveRead

@[expose] public section

/-! # Read a retained weight from the original loop at its old index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ClassPlay
namespace Survive
variable {a : α → Node} {l : ∀ i, List (a i).v.P.I} {B : ∀ i, Finset (a i).v.P.I}
    (s : Listed (a := a) Γ l B)
include s

theorem old_at {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ i, Fin (order (l (e i)) (B (e i))).length)
    (hj : Num Δ (fun i => (j i).val)) :
    Num Δ (fun i => (old (l (e i)) (B (e i)) (j i)).val) :=
  lookup (a := a ∘ e) (l := fun i => l (e i)) (B := fun i => B (e i))
    (s.pull e inc.port inc.value) j hj

theorem weight (h : Node.Weights Γ a l) :
    Num (Γ.bindFin fun i => (order (l i) (B i)).length)
      (fun z => (a z.1).v.P.u ((order (l z.1) (B z.1)).get z.2).val) := by
  let k := fun i => (order (l i) (B i)).length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := old_at s inc Sigma.snd (Num.finIndex Γ k)
  apply (w.add (Num.const _ 1)).ones.letWord
  let e := fun z : Σ i, Fin (k i) => (⟨z.1,old (l z.1) (B z.1) z.2⟩ :
    Σ i, Fin (l i).length)
  simp only [index]
  exact h.weight.ones.pull e (Option.map some) (by rintro (_|_) _ <;> rfl)

end Survive

end GI.LogSquared.FrameRAM
end
