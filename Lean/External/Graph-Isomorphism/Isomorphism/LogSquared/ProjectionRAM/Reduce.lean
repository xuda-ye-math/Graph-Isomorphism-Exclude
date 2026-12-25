module

public import Isomorphism.LogSquared.ProjectionRAM.Select

@[expose] public section

/-! # Close projection uniformly from the vector case and short strings -/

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

theorem extend {l m a b c r : ℕ} {script : Script}
    (h : WindowCall.Account K l a b x script)
    (hl : l ≤ m) (ha : a ≤ c) (hb : b ≤ r) :
    WindowCall.Account K m c r x script := by
  refine ⟨h.count.trans (Chief.raise ha hb),?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := h.events z hz
  exact ⟨v,hv.trans (Nat.pow_le_pow_right
    ((by decide : 0 < 2).trans_le (LogSquaredBudget.domain_two _ _)) (Nat.succ_le_succ hl)),rfl⟩

namespace Elementary
variable {K} (E : Elementary K j)

theorem account (y : Site x) :
    WindowCall.Account K (max (range j) E.l) E.a E.b x ((E.choose main) y).log := by
  unfold choose
  split
  · exact extend K (pricePerfect main K y _) (le_max_left _ _) (Nat.zero_le _) (Nat.zero_le _)
  · exact extend K (E.bill y _) (le_max_right _ _) le_rfl le_rfl

include E in
theorem solver {p : Program} (h : LogSquaredWindow.OnLayer (WindowCall.ports (k+1)) K p)
    (main : GI.CFSG) : Nonempty (Solver j k) :=
  WindowCall.solver K _ h (E.choose main) (E.program main) (fun y => E.account main y)

end Elementary

theorem solve {P : Lang.Program} {f : ℕ} (h : GI.Faithful.Window.HJ.Strings P f) (main : GI.CFSG)
    (e : ∀ K, Nonempty (Elementary K j)) : Nonempty (Solver j k) := by
  obtain ⟨B,p,hp⟩ := LogSquaredWindow.cyclic h (WindowCall.ports (k+1))
  obtain ⟨E⟩ := e B
  exact E.solver hp main

end Site

end GI.LogSquared.ProjectionRAM
end
