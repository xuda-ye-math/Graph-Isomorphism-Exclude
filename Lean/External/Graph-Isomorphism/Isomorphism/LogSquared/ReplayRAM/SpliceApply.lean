module

public import Isomorphism.LogSquared.ReplayRAM.SpliceInputs

@[expose] public section

/-! # Inline an indexed family of dialogues inside a parent replay -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Splice


open GI.RAM.First.Image
variable {α : Type} {Γ : Formula.Context α} {u : α → Bits} {d : α → List Item}

theorem uniform (hr : Root Γ d u) (hc : ChildRead Γ d) :
    Stack.Uniform Γ (fun i => law (d i) (u i)) := by
  intro β Δ g inc x l y ok hw
  apply Plays.cases (empty hw)
  · let f := @Subtype.val β (fun i => x i = [])
    have inc' : Inclusion Γ (Δ.reindex f) (g ∘ f) :=
      ⟨inc.port,fun p i => inc.value p (f i)⟩
    exact (prepend [true,true] (hr inc')).congr
      (fun i => (outside (ok i.val) i.property).1.symm)
      (fun i => (outside (ok i.val) i.property).2.symm)
  let f := @Subtype.val β (fun i => ¬ x i = [])
  have inc' : Inclusion Γ (Δ.reindex f) (g ∘ f) :=
    ⟨inc.port,fun p i => inc.value p (f i)⟩
  choose z hz read rows out using fun i : {i // ¬ x i = []} =>
    select (ok i.val) i.property
  have h := ((hw.reindex f).drop (Num.const _ 1)).congr
    (fun i => show (x (f i)).drop 1 = (z i).cell.1 by rw [show x (f i) = _ from read i]; rfl)
  exact (prepend [false] (hc inc' z hz h)).congr (fun i => (rows i).symm)
    (fun i => (out i).symm)

theorem inlineAll (hr : Root Γ d u) (hc : ChildRead Γ d)
    {m n : α → ℕ} (hm : Num Γ m) (hn : Num Γ n)
    (size : ∀ i, (u i).length ≤ m i)
    (rows : ∀ i, ∀ z ∈ d i, z.cell.1.length+1 ≤ m i ∧ z.cell.2.length ≤ m i)
    (count : ∀ i, (d i).length ≤ n i) :
    Plays Γ (fun i => (d i).flatMap Item.inner) u :=
  Stack.replay (uniform hr hc) (Word.const Γ []) hm ((Num.const Γ 1).add hn)
    (fun i => Nat.add_le_add_left (count i) 1) (fun i => run _ _ (size i) (rows i))

end Splice

end GI.LogSquared.Replay
end
