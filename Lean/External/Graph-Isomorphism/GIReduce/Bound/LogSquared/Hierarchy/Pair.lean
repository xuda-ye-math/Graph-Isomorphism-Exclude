module

public import GIReduce.Bound.LogSquared.Hierarchy.Transport

@[expose] public section

/-!
# Evaluating every ordered pair of parents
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

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d)

variable {ρ : RightAction H (Fin n)} (p : Layer ρ τ) (hp : ∀ a, (p.children a).action.Primitive)
    (hn : n ≤ N) (M : Cells H n)

def child (a : Fin k) (v : H) : Dialogue F c w u (Answer H) :=
  carry D h fee main he r hd ⟨n,k,ρ,τ,p,a,v,M⟩ (hp a) ((p.count_le a).trans hn)

def pair := Series.align D fee (σ := τ) (child D h fee main he r hd p hp hn M)

def pairPrice (m : Meter) (r : Rates) (N fee : ℕ) :=
  m.read fee 0 + childPrice m r N fee

theorem pair_trace (m : Meter) (a b : Fin k) :
    Report f m s (pairPrice m r N fee) (pair D h fee main he r hd p hp hn M a b)
      (Compatible ρ (entries M)) (p.table (entries M) a b) := by
  apply align_trace D fee f p _ _ a b
  intro i v
  exact carry_trace D h fee f main he r hd ⟨n,k,ρ,τ,p,i,v,M⟩ (hp i) ((p.count_le i).trans hn) m


end GI.LogSquared.Wide.Hierarchy
end
