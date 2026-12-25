module

public import GIReduce.Bound.LogSquared.Principal.Schedule
public import GIReduce.Bound.LogSquared.Active.Install
public import GIReduce.Abelian.Types.Ordinary.Ports

@[expose] public section

/-!
# A permitted linear table uses the actual top action and the root polynomial size
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Principal
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

variable (ht : F.Exact) (hs : Mixed.Source y.frame F)
open GI.FiniteAlgebra.Transport
variable {N : ℕ} (U : Focused.Early.Space R c w u N e)
    (T : Focused.TablesAt R c w u N work calls)
    (hm : (Matching.packet Available.extent).eval (Scales.mk d).P g.measure ≤ N)
    (I : q.task.LinearTable F)

set_option exponentiation.threshold 2048 in
theorem room (hg : g.measure ≤ Cost.extent j e ^ 10) (hr : Equations.tablePower e ≤ w) :
    (Matching.packet Available.extent).eval (Scales.mk d).P g.measure ≤ Origin.size j w w := by
  rw [Matching.packet_eval,Available.extent,Monomial.eval,pow_zero,one_mul]
  apply le_trans _ (Equations.rows_fit j hr)
  apply Nat.pow_le_pow_left
  apply (Nat.pow_le_pow_left hg _).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (j.min_measure.trans
    (Cost.room j e))) (by change 10*(13*12) ≤ 1561 + ShortClass.degreePower; omega)

def matching (ok : q.task.Permitted F ht I) : Focused.Match R c w u work calls F.degree I :=
  Equations.headMatch main y U (q.task.orbitNumbered F ht)
    ((q.task.top_size F ht).trans hs.top) T I (le_trans ok hm)


end GI.LogSquared.Wide.Principal
end
