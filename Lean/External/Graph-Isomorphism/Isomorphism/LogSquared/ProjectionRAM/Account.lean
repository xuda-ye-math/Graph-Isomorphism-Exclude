module

public import Isomorphism.LogSquared.ProjectionRAM.Window

@[expose] public section

/-! # Aggregating genuine task occurrences into the charge of an entire chief walk -/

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
open GI.Faithful.Window
open GI.LogSquaredBudget (power sum constant coefficient)
open GI.Quartic.Table.Lower.Segments
namespace WindowCall
variable {a b n : ℕ} {p : Program}

variable (K : Cyclic.Block) (l : ℕ)

def Requests (x : One j) (log : Script) : Prop :=
  ∀ z ∈ log, ∃ v : Request, v.width ≤ Listed.limit x.x.d x.N l ∧ v.event K = z

structure Account (a b : ℕ) (x : One j) (log : Script) : Prop where
  count : log.length ≤ LogSquaredBudget a b x.N x.x.d
  events : Requests K l x log

theorem solver (h : LogSquaredWindow.OnLayer (ports (k+1)) K p)
    (s : Site.Step j) (spec : Site.Runs s)
    (budget : ∀ {x : One j} (u : Site x), Account K l a b x (s u).log) :
    Nonempty (Solver j k) := by
  obtain ⟨M,c,r,exec⟩ := Visit.program K h l
  obtain ⟨u,v,size⟩ := Visit.size l
  apply Site.total s spec (p := M) (a := a+c+u) (b := b+r+v)
  intro x y
  refine ⟨(budget y).count.trans (GI.LogSquared.Chief.raise (by omega) (by omega)),?_⟩
  intro z hz
  obtain ⟨t,small,rfl⟩ := (budget y).events z hz
  let w : Visit l := ⟨x.x.d,x.N,t,small⟩
  refine ⟨(size w).trans (GI.LogSquared.Chief.raise (by omega) (by omega)),?_⟩
  intro st hs clean
  exact (exec w st hs clean).mono (GI.LogSquared.Chief.raise (by omega) (by omega))

end WindowCall

end GI.LogSquared.ProjectionRAM
end
