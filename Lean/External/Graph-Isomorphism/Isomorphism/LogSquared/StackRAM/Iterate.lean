module

public import Isomorphism.LogSquared.StackRAM.Walk

@[expose] public section

/-!
# A single uniform loop, independent of the height of the tree
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {α : Type} {Γ : Formula.Context α} {R : α → Rule}

theorem iterate (law : Uniform Γ R) {a out : α → Bits} {N B : α → ℕ}
    (ha : Word Γ a) (init : ∀ i, (a i).headD false = false)
    (hn : Num Γ N) (hb : Num Γ B)
    (run : ∀ i, ∃ t ≤ N i, Walk (R i) (B i) (a i) (stop (out i)) t) :
    Word Γ out := by
  choose t ht paths using run
  choose v hv using fun i => (paths i).stream rfl
  have step : Affine.Sticky.Step Γ N v := by
    intro β Δ g inc k _ _ active state
    exact tick_word law inc (fun i => (hv (g i)).step (k i) (active i)) state
  have h := Affine.Sticky.iterate (ha.congr fun i => (hv i).start.symm) hn step
    (fun i => (congrArg (fun u : Bits => u.headD false) (hv i).start).trans (init i))
    (fun i j _ => (hv i).hold j) (ha.length.add (hn.mul hb))
    (fun i j _ hj => ((hv i).size j hj).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (ht i)) _))
  apply (h.drop (Num.const Γ 1)).congr
  intro i
  change (v i (N i+1)).drop 1 = _
  rw [(hv i).last _ ((ht i).trans (Nat.le_succ _))]
  rfl

end GI.LogSquared.Feedback.Stack
end
