module

public import Isomorphism.LogSquared.FrameRAM.MarkPrefix

@[expose] public section

/-! # Compare the site indices of all pairs in the extra prefix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
namespace Marks

theorem below {x y : α → ℕ} (hx : Num Γ x) (hy : Num Γ y) :
    Num Γ (fun i => bit (x i < y i)) := by
  apply (hx.iteLt hy (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem atMost {x y : α → ℕ} (hx : Num Γ x) (hy : Num Γ y) :
    Num Γ (fun i => bit (x i ≤ y i)) :=
  (bit_not (below hy hx)).congr fun _ => congrArg bit (propext not_lt)

variable {n d : α → ℕ} {m : ∀ i, Fin (n i) → ℕ}

theorem compareAll (hn : Num Γ n) (hd : Num Γ d)
    (hm : Num (Γ.bindFin n) (fun z => m z.1 z.2)) :
    Num Γ (fun i => bit (∀ j k : Fin (n i),
      ¬ (j.val < d i ∧ k.val < d i ∧ m i j ≠ m i k))) := by
  let t := fun z : Σ i, Fin (n i) => n z.1
  let Δ := Γ.bindFin n
  have hk := Num.finIndex Δ t
  have mk : Num (Δ.bindFin t) (fun z => m z.1.1 z.2) :=
    hm.pull (Δ := Δ.bindFin t) (fun z => ⟨z.1.1,z.2⟩) (Option.map some)
      (fun k _ => by cases k <;> rfl)
  apply bit_forall (q := fun i j => ∀ k : Fin (n i),
    ¬ (j.val < d i ∧ k.val < d i ∧ m i j ≠ m i k)) hn
  apply bit_forall (q := fun z k =>
    ¬ (z.2.val < d z.1 ∧ k.val < d z.1 ∧ m z.1 z.2 ≠ m z.1 k)) (hn.liftFin n)
  exact bit_not (bit_and ((below (Num.finIndex Γ n) (hd.liftFin n)).liftFin t)
    (bit_and (below hk ((hd.liftFin n).liftFin t)) (bit_not (bit_eq_num (hm.liftFin t) mk))))

end Marks

end GI.LogSquared.FrameRAM
end
