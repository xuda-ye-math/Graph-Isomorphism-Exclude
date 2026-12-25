module

public import GIReduce.Bound.LogSquared.Chief.Walk
public import Isomorphism.LogSquared.ProjectionRAM.Rewind

@[expose] public section

/-! # One uniform charge covers all rows and preserves ordered calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.First.Quartic
namespace Site
variable (s : Step j)

theorem visible (run : Runs s) : Transcript.Visible (transcript s) := by
  intro β Δ z h
  apply (rewind s h (run := run)).finish
  intro γ f w
  exact Engine.Pairs.finish (h.given.reindex f)
    (fun i => (record s (z (f i))).bottom.data) w

variable {a b : ℕ} {p : Program}

def Charged (p : Program) (k a b : ℕ) (x : One j) (l : Script) : Prop :=
  let cost := LogSquaredBudget a b x.N x.x.d
  l.length ≤ cost ∧ ∀ z ∈ l, z.1.length ≤ cost ∧ Charge p k (header x.x.d z.1) z.2 cost

theorem total (run : Runs s) (bill : ∀ {x : One j} (v : Site x), Charged p (k+1) a b x (s v).log) :
    Nonempty (Solver j k) := by
  let t := transcript s
  let d := fun q : One j => q.x.d
  let cost := fun q : One j => LogSquaredBudget a b q.N (d q)
  have budget : Paid One.N d cost := ⟨a,b,fun _ => le_rfl⟩
  have cap : Paid One.N d (fun q : One j => (record s q).rows.length) := by
    refine ⟨0,3,fun q => ?_⟩
    have k := (Nat.le_succ _).trans (record s q).count.le
    exact k.trans ((route q).levels_bound.trans (GI.LogSquared.Chief.levels q.size))
  have count : Paid One.N d (fun q => (t q).log.length) := by
    apply (cap.mul budget).mono
    intro q
    exact GI.Query.flatMap_length_le (record s q).rows (fun v => (s v).log)
      (cost q) (fun v _ => (bill v).1)
  have calls (q : One j) (z : Bits × Bits) (hz : z ∈ (t q).log) :
      z.1.length ≤ cost q ∧ Charge p (k+1) (header q.x.d z.1) z.2 (cost q) := by
    obtain ⟨v,_,h⟩ := List.mem_flatMap.mp hz
    exact (bill v).2 z h
  exact Transcript.solver t (visible s run) count budget budget (child := p)
    (fun q z hz => (calls q z hz).1) (fun q z hz => (calls q z hz).2)

end Site

end GI.LogSquared.ProjectionRAM
end
