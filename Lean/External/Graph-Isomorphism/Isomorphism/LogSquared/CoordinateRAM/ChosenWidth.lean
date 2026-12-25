module

public import Isomorphism.LogSquared.CoordinateRAM.Admissible

@[expose] public section

/-! # Select the first admissible width and recover its bounded label count -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)
variable (nd : Num Γ d) (hl : ∀ i, compress (C i) (a i))

variable [∀ i, Nontrivial (M i).V]
include h ha nd
theorem firstWidth : Num Γ (fun i => Physical.width (C i) (a i) (hl i)) := by
  let n := fun i => Physical.count (C i) (a i) (hl i) + 1
  let w : ∀ i, Fin (n i) := fun i => ⟨_,Nat.lt_succ_of_le
    (Physical.width_le (C i) (a i) (hl i))⟩
  let test := fun i (j : Fin (n i)) => (alternatingSlot (C i) (a i) (hl i)).eligible j.val
  have hn : Num Γ n := (letterCount h a ha nd hl).add (Num.const _ 1)
  have ht := admissible (h.liftFin n) (fun z => a z.1) (ha.liftFin n)
    (nd.liftFin n) (fun z => hl z.1)
    (fun z => z.2.val) (Num.finIndex _ _) (fun z => Nat.le_of_lt_succ z.2.isLt)
  exact firstFin (p := test) hn ht w
    (fun i => (alternatingSlot (C i) (a i) (hl i)).chosen)
    (fun i _ => Nat.find_min (alternatingSlot (C i) (a i) (hl i)).exists_size)

theorem labelCount : Num Γ (fun i => (Physical.count (C i) (a i) (hl i)).choose
    (Physical.width (C i) (a i) (hl i))) := by
  have hlw := fun i => Physical.width_le (C i) (a i) (hl i)
  have hw := binomial (letterCount h a ha nd hl) (firstWidth h a ha nd hl) hlw
  apply boundedBinary hw (Cap.fixed_power (h.activeDegree a ha) 32)
  intro i
  have ht := (Physical.eligible (C i) (a i) (hl i) (hlw i)).mp
    (alternatingSlot (C i) (a i) (hl i)).chosen
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans ht.2.1

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
