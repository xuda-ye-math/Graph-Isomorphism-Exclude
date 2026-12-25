module

public import GIReduce.Bound.LogSquared.Series.Primitive
public import GIReduce.Table.Fixed.Merge.Aligned
public import GIReduce.Table.Block.Build

@[expose] public section

/-!
# Transporting a primitive result back to the original group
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

variable (x : Aligned H) (hp : x.action.Primitive) (hn : x.degree ≤ N)

def carry : Dialogue F c w u (Answer H) :=
  .charge fee ((Series.primitive (x.nested D) x.action h fee main he r hd hp hn
    (x.restricted D)).bind (fun y => .done (x.restore D y)))

def childPrice (m : Meter) (r : Rates) (N fee : ℕ) :=
  m.read fee 0 + m.read (localBound r N fee) (requestBound r N)

theorem carry_trace (m : Meter) :
    Report f m s (childPrice m r N fee) (carry D h fee main he r hd x hp hn)
      (Compatible x.source (entries x.c)) x.solutions := by
  have ht := primitive_trace (x.nested D) x.action h fee f main he r hd hp hn (x.restricted D)
  unfold carry
  refine ⟨?_,?_,?_⟩
  · rw [Meter.charge,Meter.bind,Meter.done,Nat.add_zero]
    exact Nat.add_le_add_left (m.bound f ht.1 ht.2.1) _
  · rw [Query.run,Query.run_bind,Query.run]
    exact x.restore_small D ht.2.2.1
  intro hc ok
  rw [Query.run,Query.run_bind,Query.run]
  apply x.restore_exact D hc
  apply ht.2.2.2 (x.compatible D hc)
  intro q hq
  apply ok
  rw [Query.requests,Query.requests_bind,Query.requests,List.append_nil]
  exact hq


end GI.LogSquared.Wide.Hierarchy
end
