module

public import Isomorphism.LogSquared.RelativeRAM.Series.SquareEnd

@[expose] public section

/-! # Skipping inaccessible pairs and passing the chosen transporter to a visit -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

def Selected {H : Type} [Group H] {d s n : ℕ} (R : Numbered d s H)
    (σ : RightAction H (Fin n)) (a : Fin n) (g : H) : Prop :=
  ∃ z, transporter R σ a (σ.act a g) = some z ∧ z.rep = g

theorem selected {H : Type} [Group H] {d s n : ℕ} {R : Numbered d s H}
    {σ : RightAction H (Fin n)} {a b : Fin n} {z : GeneratorCoset H}
    (h : transporter R σ a b = some z) : Selected R σ a z.rep := by
  refine ⟨z,?_,rfl⟩
  rw [Layer.moves _ _ _ h,h]

def VisitRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem}, Known Γ p →
    ∀ v : ∀ i, Section (p i).x, Read Γ v →
    ∀ (a : ∀ i, Fin (v i).p.count) (g : ∀ i, (p i).x.H),
    Num Γ (fun i => (a i).val) → Scan.Table Γ (fun i => (p i).x.D.base.action (g i)) →
    (∀ i, Selected (p i).x.D.base (v i).p.action (a i) (g i)) →
    Plays Γ (fun i => Stack.script ((v i).visitCalls main (p i).he r (p i).hd (a i) (g i)))
      (fun i => (p i).x.result ((v i).visit main (p i).he r (p i).hd (a i) (g i)))

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
variable {v : ∀ i, Section (p i).x}

theorem pair (run : VisitRuns main r) (k : Known Γ p) (h : Read Γ v)
    (a b : ∀ i, Fin (v i).p.count) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Plays Γ (fun i => Stack.script ((v i).aligned main (p i).he r (p i).hd (a i) (b i)))
      (fun i => (p i).x.result ((v i).align main (p i).he r (p i).hd (a i) (b i))) := by
  let z := fun i => transporter (p i).x.D.base (v i).p.action (a i) (b i)
  have ht : Word Γ (fun i => (p i).x.reply (z i)) :=
    First.Quartic.LowerOps.transport (fun i => (p i).x.D.base) (fun i => (v i).p.action)
      (a := a) (b := b) h.scope.degree h.parents h.induced ha hb
  apply Plays.option (RelativeRun.empty (x := fun i => (p i).x) z ht)
  · intro β e none
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro i
      rw [Section.aligned,show transporter _ _ _ _ = _ from none i]
      rfl
    intro i
    rw [Section.align,VisibleTable.align,show transporter _ _ _ _ = _ from none i]
    rfl
  intro β e y yes
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have hw : Word (Γ.reindex e) (fun i => (p (e i)).x.reply (some (y i))) :=
    (ht.reindex e).congr fun i => congrArg (p (e i)).x.reply (yes i)
  have hg := (First.Listed.Merge.rep_word (h.scope.degree.reindex e) hw).congr
    (fun i => First.Listed.Merge.rep_eq (p (e i)).x.D.base (y i))
  apply (run (k.pull inc) _ (h.pull inc) (fun i => a (e i))
    (fun i => (y i).rep) (ha.reindex e) hg (fun i => selected (yes i))).congr
  · intro i
    rw [Section.aligned,show transporter _ _ _ _ = _ from yes i]
  intro i
  rw [Section.align,VisibleTable.align,show transporter _ _ _ _ = _ from yes i]
  rfl

theorem pairs (run : VisitRuns main r) : PairRuns main r := by
  intro α Γ p k v h β Δ e port value a b ha hb
  have inc : Inclusion Γ Δ e := ⟨port,value⟩
  exact pair run (k.pull inc) (h.pull inc) a b ha hb

end GI.LogSquared.Wide.Wire.RelativeCascade
end
