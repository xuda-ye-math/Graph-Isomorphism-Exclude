module

public import Isomorphism.LogSquared.ProjectionRAM.Branch

@[expose] public section

/-! # Reduce the complete chief chain to the elementary-layer routine -/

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

structure Elementary (K : GI.LogSquared.Cyclic.Block) (j : ℕ) where
  l : ℕ
  a : ℕ
  b : ℕ
  run : ∀ {x : One j} (y : Site x), y.B.VectorLayer y.U → y.Result
  code : ∀ {β : Type} {Δ : Formula.Context β} {z : β → One j}
    (y : ∀ i, Site (z i)) (v : ∀ i, (y i).B.VectorLayer (y i).U), Read Δ y →
    Plays Δ (fun i => (run (y i) (v i)).log) (fun i => (run (y i) (v i)).answer)
  bill : ∀ {x : One j} (y : Site x) (v : y.B.VectorLayer y.U),
    WindowCall.Account K l a b x (run y v).log

namespace Elementary
variable {K} (E : Elementary K j)

def choose : Step j := by
  classical
  exact fun {_} y =>
    if h : y.chiefRow then perfect main K y (y.rightTag h) else E.run y (y.leftTag h)

theorem program : Runs (E.choose main) := by
  intro β Δ z y h
  apply Plays.cases (flag h)
  · let f := @Subtype.val β (fun i => (y i).chiefRow)
    apply (runPerfect main K (h.reindex f) (fun i => (y (f i)).rightTag i.property)).congr
    · intro i
      simp only [choose,dite_eq_left i.property,f]
    · intro i
      simp only [choose,dite_eq_left i.property,f]
  · let f := @Subtype.val β (fun i => ¬ (y i).chiefRow)
    apply (E.code _ (fun i => (y (f i)).leftTag i.property) (h.reindex f)).congr
    · intro i
      simp only [choose,dite_eq_right i.property,f]
    · intro i
      simp only [choose,dite_eq_right i.property,f]

end Elementary
end Site

end GI.LogSquared.ProjectionRAM
end
