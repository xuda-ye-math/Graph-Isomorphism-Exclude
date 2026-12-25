module

public import GIReduce.Bound.LogSquared.Hierarchy.Solve
public import GIReduce.Bound.LogSquared.VisibleTable.Primitive

@[expose] public section

/-!
# Transport within the parent stabilizer
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series GI.Faithful.Ordinary.Table.Local
variable (hi : μ.ker ≤ D.embed.range)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)
variable (x : Aligned H) (hf : (μ.comp D.embed).ker ≤ x.source.toPerm.ker)
    (hp : x.action.Primitive) (hn : x.degree ≤ N)

def carry : Dialogue F c w u (Answer H) :=
  .charge fee ((primitive (x.nested D) h fee x.action hp (inside D x hi hf) (fixed D x hf)
    main he r hd hk hn (x.restricted D)).bind (fun y => .done (x.restore D y)))

theorem carry_trace (env : OneSided.Envelope R d N) (meter : Meter) :
    Report f meter s (Hierarchy.childPrice meter r N fee) (carry D h fee hi main he r hd hk x hf hp hn)
      (Compatible x.source (entries x.c) ∧ Row.Rows (μ.comp D.embed).ker x.c) x.solutions := by
  have ht := primitive_trace (x.nested D) h fee f x.action hp (inside D x hi hf) (fixed D x hf)
    main he r hd hk hn (x.restricted D) env
  unfold carry
  refine ⟨?_,?_,?_⟩
  · rw [Meter.charge,Meter.bind,Meter.done,Nat.add_zero]
    exact Nat.add_le_add_left (meter.bound f ht.1 ht.2.1) _
  · rw [Query.run,Query.run_bind,Query.run]
    exact x.restore_small D ht.2.2.1
  intro hc ok
  rw [Query.run,Query.run_bind,Query.run]
  apply x.restore_exact D hc.1
  apply ht.2.2.2 (x.compatible D hc.1) (rows D x hc.1 hc.2)
  intro q hq
  apply ok
  rw [Query.requests,Query.requests_bind,Query.requests,List.append_nil]
  exact hq

end GI.LogSquared.Wide.VisibleTable
end
