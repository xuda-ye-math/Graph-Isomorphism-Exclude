module

public import Isomorphism.LogSquared.ProjectionRAM.Total
public import GIMachine.Window.LogSquared.Cyclic
public import GIMachine.First.Quartic.Segments.Moves

@[expose] public section

/-! # A short string comparison with the entire caller frame preserved -/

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

def ports (k : ℕ) : Stacks.Ports := ⟨0,3,30+k,by decide,by omega,by omega⟩

def restore (p : Program) := p.seq (move 3)

theorem charge {u v : Bits} (h : ∀ s, (ports k).ready s → RunsTo p (s.set 0 u) (s.set 3 v) n) :
    Charge (restore p) k u v (1+n+(10*n+3)) := by
  intro s hs hc
  let t := s.set 0 []
  have ht : (ports k).ready t := by
    refine ⟨State.set_here ..,?_,?_⟩
    · show t.reg 3 = []
      unfold t
      rw [State.set_other _ (by decide)]
      exact hc.2.1
    intro i hi
    change 30+k ≤ i at hi
    unfold t
    rw [State.set_other _ (by omega)]
    exact hs _ hi
  have e := h t ht
  have len := Driver.register_length e 3
  rw [State.set_here,State.set_other _ (by decide),show t.reg 3 = [] from ht.2.1,
    List.length_nil,zero_add] at len
  have r := move_run 3 (by decide) t v ht.2.1
    (by unfold t;rw [State.set_other _ (by decide)];exact hc.1)
  rw [show t.reg 0 = [] from ht.1,List.append_nil] at r
  have run := e.seq r
  unfold t at run
  rw [State.set_set,State.set_set] at run
  exact run.mono (by omega)

end WindowCall

end GI.LogSquared.ProjectionRAM
end
