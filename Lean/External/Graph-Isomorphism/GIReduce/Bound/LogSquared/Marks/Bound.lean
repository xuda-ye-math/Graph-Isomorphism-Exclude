module

public import GIReduce.Bound.LogSquared.Marks.Display

@[expose] public section

/-!
# A polynomial degree and a linear dependence on local log order

Each row is a union of small fibers over positions in one original
slot. The number of such positions is bounded by its log order.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open Function
variable {F} (x : F.RowSource)

def rankedFiber {A B R : Type} (C : A → Type) (e : Sigma C ≃ B)
    (l : A → R) (m : B → R) (h : ∀ p, m (e p) = l p.1) (t : R) :
    {i // m i = t} ≃ Σ a : {a // l a = t}, C a.val :=
  (Equiv.subtypeEquiv e (p := fun p => l p.1 = t)
    (q := fun i => m i = t) (fun p => by rw [h])).symm.trans
      (Equiv.subtypeSigmaEquiv C (fun a => l a = t))


variable (r : x.Row b)

def fiberEquiv : (display b x).Fiber r ≃ Σ a : x.Orbit b r, Fiber F b a.val :=
  rankedFiber (Fiber F b) ((tuple F b).trans (index F b))
    (x.rowOf b) (owner b x) (fun p => owner_number b x (tuple F b p)) r

theorem fiber_bound (main : GI.CFSG) :
    Nat.card ((display b x).Fiber r) ≤ span d * Nat.card (x.Orbit b r) := by
  rw [Nat.card_congr (fiberEquiv b x r),Nat.card_sigma,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun a _ => bound F b a.val main)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

def exponent := ShortClass.degreePower+3

theorem narrow (d : ℕ) : span d ≤ (d+2)^exponent :=
  Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_left (by decide : 1 ≤ 3) ShortClass.degreePower)

theorem degree (F : Frame j) (main : GI.CFSG) :
    count F b ≤ ((d+2)*j.measure)^exponent := by
  rw [mul_pow]
  have ht := (by decide : 0 < 16).trans_le j.min_measure
  exact (size F b main).trans (Nat.mul_le_mul (narrow d)
    ((F.position_measure b).trans (Nat.pow_le_pow_right ht (Nat.le_add_left 3 _))))

theorem bounded (main : GI.CFSG) :
    (display b x).Bounded d (d+2) j.measure exponent F.maxLog where
  degree := degree b F main
  width r := (fiber_bound b x r main).trans (Nat.mul_le_mul (narrow d) (x.orbit_max b r))
  classBound := points_class b x

end GI.LogSquared.Marks
end
