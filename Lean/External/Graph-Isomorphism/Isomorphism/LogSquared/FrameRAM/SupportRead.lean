module

public import Isomorphism.LogSquared.FrameRAM.SupportCover

@[expose] public section

/-! # Read a support digit without storing the list of supports -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Support
open GI.RAM.First.Quartic.LabelScheme
variable {n k : α → ℕ} (hn : Num Γ n) (hk : Num Γ k)
    (hc : Num Γ (fun i => (words (n i) (k i)).length))

include hn hk hc in
theorem read (j : ∀ i, Fin (words (n i) (k i)).length)
    (hj : Num Γ (fun i => (j i).val)) (r : ∀ i, Fin (k i)) (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => (((words (n i) (k i)).get (j i)) (r i)).val) := by
  let d := fun i => List.finRange (k i)
  let f := fun i (_ : Fin (k i)) => n i+1
  let _ : ∀ i x, NeZero (f i x) := fun _ _ => inferInstanceAs (NeZero (_+1))
  have hl : Num Γ (fun i => (d i).length) := hk.congr fun i => List.length_finRange.symm
  have he : Radix.Entries (Γ := Γ) f d := by
    intro β Δ e inc _ _
    exact (hn.add (Num.const Γ 1)).weaken inc
  let t := fun i => (⟨(r i).val,by simp [d]⟩ : Fin (d i).length)
  apply (Radix.digit f d hc (fun _ => le_rfl) he hl (fun _ => List.nodup_finRange _)
    (k := j) hj (j := t) hr).congr
  intro i
  have eq : (d i).get (t i) = r i := by simp [d,t]
  exact congrArg (fun y => (((words (n i) (k i)).get (j i)) y).val) eq

include hn hk hc in
theorem present (j : ∀ i, Fin (words (n i) (k i)).length)
    (hj : Num Γ (fun i => (j i).val)) (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => bit (∃ r, (((words (n i) (k i)).get (j i)) r).val = (x i).val)) := by
  apply bit_exists hk
  exact bit_eq_num (read (hn.liftFin k) (hk.liftFin k) (hc.liftFin k) (fun z => j z.1)
    (hj.liftFin k) Sigma.snd (Num.finIndex Γ k)) (hx.liftFin k)

end Support

end GI.LogSquared.FrameRAM
end
