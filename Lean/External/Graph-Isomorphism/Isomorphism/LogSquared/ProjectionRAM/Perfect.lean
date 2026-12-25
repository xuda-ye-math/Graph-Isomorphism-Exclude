module

public import Isomorphism.LogSquared.ProjectionRAM.Segments

@[expose] public section

/-! # A perfect chief step with exactly one priced short comparison -/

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
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
namespace Site
variable {u : ∀ i, Site (q i)}
open GI.Simple
variable (main : GI.CFSG) (K : GI.LogSquared.Cyclic.Block)

def perfect (y : Site x) (v : PerfectStep y.B y.U) : y.Result :=
  let z := factor main y v
  ⟨Selected.result main K z,fun _ ha => Chief.compare_length K (Selected.action main z) z.z ha,
    [(Selected.request main z).event K]⟩

theorem runPerfect (h : Read Γ u) (v : ∀ i, PerfectStep (u i).B (u i).U) :
    Plays Γ (fun i => (perfect main K (u i) (v i)).log)
      (fun i => (perfect main K (u i) (v i)).answer) := by
  apply Plays.finish ((seen main h v).exchange main K)
  intro β f hw
  exact (Engine.Pairs.convert (fun i => (q (f i)).x)
    (fun i => (perfect main K (u (f i)) (v (f i))).out.data)
    (h.given.given.n.reindex f)).mpr hw

abbrev range (j : ℕ) := j + ShortClass.degreePower + 2

theorem pricePerfect (y : Site x) (v : PerfectStep y.B y.U) :
    WindowCall.Account K (range j) 0 0 x (perfect main K y v).log := by
  let z := factor main y v
  constructor
  · change 1 ≤ LogSquaredBudget 0 0 x.N x.x.d
    simp [LogSquaredBudget]
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨Selected.request main z,Chief.short (Selected.action main z) (Selected.pair z)
    rfl (Selected.limit main z rfl x.size),rfl⟩

end Site

end GI.LogSquared.ProjectionRAM
end
