module

public import GIReduce.Bound.LogSquared.Focused.Table
public import GIReduce.Bound.LogSquared.Hierarchy.Solve

@[expose] public section

/-!
# A common table service for the three focused calls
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

include main he hd in
def service : Focused.TablesAt F c w u N (price .work r N fee) (price .calls r N fee) := by
  intro G _ s R S x hx h
  have hn : x.rows ≤ N := by have := (x.header R).trans hx; omega
  refine ⟨solve h fee main he r hd x hn,?_,?_⟩
  · intro f ok
    have ht := solve_trace h fee f main he r hd x hn .work
    exact ⟨ht.2.2 trivial ok,ht.2.1⟩
  intro f
  exact ⟨(solve_trace h fee f main he r hd x hn .work).1,
    (solve_trace h fee f main he r hd x hn .calls).1⟩

variable {work calls : ℕ}
    (hw : price .work r N fee ≤ work) (hq : price .calls r N fee ≤ calls)

include main he hd hw hq in
def install : Focused.TablesAt F c w u N work calls := by
  intro G _ s R S x hx h
  let y := service (F := F) (c := c) (u := u) fee main he r hd S x hx h
  exact ⟨y.body,y.exact,fun f => ⟨(y.priced f).1.trans hw,(y.priced f).2.trans hq⟩⟩


end GI.LogSquared.Wide.Hierarchy
end
