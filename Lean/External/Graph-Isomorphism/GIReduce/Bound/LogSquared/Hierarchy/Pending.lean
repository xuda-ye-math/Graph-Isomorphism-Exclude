module

public import GIReduce.Bound.LogSquared.Joined.Install
public import GIReduce.Bound.LogSquared.Hierarchy.Origin

@[expose] public section

/-!
# All three comparisons from the same table procedure
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Hierarchy
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.Series
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
universe i
variable {e b p q : ℕ} (r : Rates) (a : ℕ)

def comparisonWork (r : Rates) (e w a b : ℕ) :=
  max (Early.exponent e (exponent r w b) * 13) (Joined.rate e a (exponent r w b) * 16)

def comparisonCalls (r : Rates) (e w : ℕ) :=
  Early.exponent e (exponent r w 0) * 10

variable (main : GI.CFSG) (y : Track.Ticket F e) (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (hf : fee ≤ Cost.workFee j b) {X : Tariff.Auxiliary.{i}}
    (go : Respond F e X (Early.rules e w A C) w u (Sum.inl y))
    (hd : 5 ≤ d) (hp : 0 < e)

def assembled (hs : comparisonWork r e w a b ≤ p) (hc : comparisonCalls r e w ≤ q)
    (affine : Equation go hd y.frame (Cost.workFee j p) (Cost.limit j q))
    (twice : ∀ z, Equation go hd (y.frame.originalFrame z) (Cost.workFee j p) (Cost.limit j q)) :
    Pending go main hd (Cost.workFee j p) (Cost.limit j q) := by
  have hm : b ≤ exponent r w b :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact Joined.pending main y (Early.ready F A C hw hu)
    (atOrigin fee main he r hd hf) fee (hf.trans (Cost.embed hm hm)) go hd hp a hs hc affine twice


end GI.LogSquared.Wide.Hierarchy
end
