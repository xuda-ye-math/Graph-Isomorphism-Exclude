module

public import GIReduce.Bound.LogSquared.Equations.Answer

@[expose] public section

/-!
# Computing the perfect section in the quotient and charging the complete scan
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p s v t n : ℕ} [Fact p.Prime]
    {N : GI.Vector.Affine.Frame.{0,0} p (Fin s) d} (x : GI.Vector.Affine.Job N)
    (T : Numbered d s N.G) (B : Linear N R c w u work calls)
    (A : Service T R c w u (rowsBound j e) v t) (fee : ℕ)
    (main : GI.CFSG) (hs : N.action.Simple) (hb : N.Bounds n)
    (hn : n ≤ Cost.extent j e ^ 130) (hg : T.gens.length = N.gens.length)

def scanBound (s : ℕ) := s^2 + s^2 * (s^2 + 1)

theorem scan_le (r : x.SearchResult (Fintype.card (Fin s) ^ 2)) :
    r.rounds + r.steps ≤ scanBound s := by
  have h := Nat.add_le_add r.length (r.bound.trans
    (Nat.mul_le_mul_right _ r.length))
  exact h.trans_eq (congrArg scanBound (Fintype.card_fin s))

def total (M work v fee : ℕ) := work + (M^2*work + (fee+v))
def count (M calls t : ℕ) := calls + (M^2*calls+t)

def tail (h : ¬ GI.Vector.Affine.Principal N.action x.f) (z : x.Reply ⊕ x.Seed) :
    Solution x R c w u (total (rowsBound j e) work v fee) (count (rowsBound j e) calls t) := by
  cases z with
  | inl a => exact Solution.done a
  | inr a =>
    let Z := Affine.prepare a hs h main
    have hr := room_for_rows Z hb hn
    rw [← hg] at hr
    have hl := Nat.pow_le_pow_left (Nat.le_of_succ_le hr.rows) 2
    exact (Solution.fromRows Z.rows T B A fee hs hr).price
      ((Nat.add_le_add_right (Nat.mul_le_mul_right work hl) _).trans (Nat.le_add_left _ _))
      ((Nat.add_le_add_right (Nat.mul_le_mul_right calls hl) _).trans (Nat.le_add_left _ _))

def projectedSolve :
    Solution x R c w u (fee + (scanBound s + total (rowsBound j e) work v fee))
      (count (rowsBound j e) calls t) := by
  refine Solution.charge ?_ fee
  match he : x.origin with
  | some a =>
    exact (Solution.translate B a he).price
      ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
  | none =>
    let h := x.origin_none he
    let r := x.first hs h
    exact ((tail x T B A fee main hs hb hn hg h r.out).charge (r.rounds + r.steps)).price
      (Nat.add_le_add_right (scan_le x r) _) le_rfl


end GI.LogSquared.Wide.Equations
end
