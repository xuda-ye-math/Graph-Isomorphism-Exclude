module

public import GIReduce.Bound.LogSquared.Joined.Price
public import GITheory.FPT.Estimates

@[expose] public section

/-!
# Supplying the three comparison fields at a common rate

The exceptional order bound occurs only in the legacy trial data.
Classification supplies it. Neither exponent below depends on it.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

variable {p m r t₀ : ℕ}
open GI.Tasks
universe i
variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (U : Early.Space R c w u N e) (P : TablesAt R c w u N (Cost.workFee j p) (Cost.limit j m))
    (fee : ℕ) (hf : fee ≤ Cost.workFee j p)
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (hd : 5 ≤ d) (he : 0 < e) (b : ℕ)

def later (ht : F.Exact) :
    Track.Later go main F ht (Cost.workFee j (rate e b p * 16))
      (Cost.limit j (Early.exponent e m * 10)) :=
  fun z => (expanded main y entry xord U P fee go hd he b (F.lateStage ht) z).price
    (work_price main y entry hf b) (call_price main y entry m)
where
  xord : Simple.ExceptionalOrder.{0} d (max 17408 ((2 * GI.CFSG.rootExponent) ^ 2)) :=
    main.aut.order

theorem more {p m : ℕ} (h : p ≤ m) : Cost.limit j p ≤ Cost.limit j m :=
  Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) h

def pending (hw : max (Early.exponent e p * 13) (rate e b p * 16) ≤ r)
    (hc : Early.exponent e m * 10 ≤ t₀)
    (affine : Equation go hd y.frame (Cost.workFee j r) (Cost.limit j t₀))
    (twice : ∀ z, Equation go hd (y.frame.originalFrame z) (Cost.workFee j r) (Cost.limit j t₀)) :
    Pending go main hd (Cost.workFee j r) (Cost.limit j t₀) := by
  have h₁ := (le_max_left _ _).trans hw
  have h₂ := (le_max_right _ _).trans hw
  have h₃ := (Nat.mul_le_mul_left (Early.exponent e m) (by decide : 8 ≤ 10)).trans hc
  exact {
    first := fun z => Early.relax (Early.install main y U P fee hf z)
      (Cost.embed h₁ h₁) (more h₃)
    later := fun z => (later main y (direct_entry _) U P fee hf go hd he b y.exact z).price
      (Cost.embed h₂ h₂) (more hc)
    copied := fun z l => (later main y (duplicate_entry _ z) U P fee hf go hd he b
      (y.frame.original_top y.exact z) l).price (Cost.embed h₂ h₂) (more hc)
    affine := affine
    twice := twice }

end GI.LogSquared.Wide.Joined
end
