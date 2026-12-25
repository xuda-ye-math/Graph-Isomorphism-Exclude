module

public import Isomorphism.LogSquared.ModelRAM.Space
public import Isomorphism.LogSquared.CoordinateRAM.Binomial
public import GITheory.LogSquared.Classical.Length

@[expose] public section

/-! # Compute the rational search depth before expanding any tuples -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.LogSquared.Classical.Twist.Data
namespace TensorPlay

variable {a h : α → ℕ}

theorem depth (ha : Num Γ a) (hh : Num Γ h) (large : ∀ i, 1 < a i) :
    Num Γ (fun i => Nat.log (a i) (h i)) := by
  let m := fun i => h i + 1
  let j : ∀ i, Fin (m i) := fun i => ⟨Nat.log (a i) (h i),Nat.lt_succ_of_le (Nat.log_le_self ..)⟩
  have p := Binary.pow (Binary.ofNum (ha.liftFin m))
    ((Num.finIndex Γ m).add (Num.const _ 1))
  refine firstFin (p := fun i r => ¬ a i ^ (r.val+1) ≤ h i)
    (hh.add (Num.const Γ 1)) (bit_not (Binary.le p (Binary.ofNum (hh.liftFin m)))) j
    (fun i => (Nat.lt_pow_succ_log_self (large i) (h i)).not_ge) ?_
  intro i r hr
  change r.val < Nat.log (a i) (h i) at hr
  have nz : h i ≠ 0 := fun he => by simp [he] at hr
  exact not_not.mpr ((Nat.le_log_iff_pow_le (large i) nz).mp hr)

theorem searchDepth (ha : Num Γ a) (hh : Num Γ h) (large : ∀ i, 1 < a i) :
    Num Γ (fun i => searchLength (a i) (h i)) :=
  depth ha (Cap.fixed_power hh 768) large

theorem searchSize (ha : Num Γ a) (hh : Num Γ h) (large : ∀ i, 1 < a i)
    (pos : ∀ i, 0 < h i) :
    Num Γ (fun i => a i ^ searchLength (a i) (h i)) :=
  boundedBinary (Binary.pow (Binary.ofNum ha) (searchDepth ha hh large))
    (Cap.fixed_power hh 768) (fun i => search_volume (a i) (pos i))

end TensorPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
