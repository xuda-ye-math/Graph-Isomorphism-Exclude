module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Transport
public import GITheory.Bound.Quartic.Local
public import GIMachine.Quartic.Affine.Advance.Arithmetic
public import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic

@[expose] public section

/-!
# Computing the local request budget from the public scale
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

open GI.Quartic GI.Bound.CurrentTop

variable {α : Type} {Γ : Context α} {d m s ℓ : α → ℕ}

theorem eta_num (hd : Num Γ d) (hw : Num Γ (fun i => workScale (d i))) :
    Num Γ (fun i => eta (d i)) := by
  have hf : Num Γ (fun i => (d i).factorial) :=
    (GI.RAM.First.Affine.Chart.Locate.Branch.factorial hw hd).congr fun i =>
      min_eq_right ((factorial_le_request _).trans (request_le_work _))
  have h := Cap.log_num hf
  exact ((Num.const _ 2).iteLe h h (Num.const _ 2)).congr fun i => by
    unfold eta
    split
    · exact (max_eq_right ‹_›).symm
    · exact (max_eq_left (le_of_not_ge ‹_›)).symm

/-- The powers used below are unary counters. Their construction is
bounded by a fixed power of the scale and of the tensor dimension. -/
structure Prices (Γ : Context α) (s ℓ : α → ℕ) : Prop where
  slots : Num Γ s
  bound : Num Γ ℓ
  power : ∀ c : ℕ, Num Γ (fun i => 2 ^ (c * (s i + ℓ i ^ 3)))

theorem prices (hd : ∀ i, 5 ≤ d i) (hw : Num Γ (fun i => workScale (d i)))
    (hm : Num Γ m) (hs : Num Γ s) (hℓ : Num Γ ℓ)
    (hs' : ∀ i, 2 ^ s i ≤ m i) (k : ℕ) (hk : ∀ i, ℓ i ≤ k * eta (d i)) :
    Prices Γ s ℓ where
  slots := hs
  bound := hℓ
  power c := Principal.Grade.power (Num.const _ 2)
    ((Num.const _ c).mul (hs.add (Cap.fixed_power hℓ 3)))
    ((Cap.fixed_power hw (c * (64 * k ^ 3))).mul (Cap.fixed_power hm c))
    (fun _ => by decide) (fun i => local_cost (hd i) (hs' i) (hk i) c)

namespace Prices

variable (h : Prices Γ s ℓ)
include h

theorem parameter : Num Γ (fun i => ℓ i + height (s i)) :=
  h.bound.add ((GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum h.slots)).add
    (Num.const _ 1))

theorem cap (hl : ∀ i, 0 < ℓ i) :
    Num Γ (fun i => 2^(ℓ i + height (s i))) := by
  refine Principal.Grade.power (Num.const _ 2) h.parameter (h.power 4097)
    (fun _ => by decide) (fun i => Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    ((Nat.le_add_left _ _).trans (local_cube (s i) (hl i)))

theorem requests : Num Γ (fun i => localRequestBound (s i) (ℓ i)) :=
  h.power ((2*localScale+245)*4097)

end Prices
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

