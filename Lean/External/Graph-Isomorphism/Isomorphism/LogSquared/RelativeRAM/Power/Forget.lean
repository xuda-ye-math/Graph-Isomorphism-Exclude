module

public import Isomorphism.LogSquared.RelativeRAM.Power.Arrow

@[expose] public section

/-! # Choose one source tag and merge every target in its fiber -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
variable {u : α → Level}
namespace Fields
variable (h : Fields Γ u)
include h

variable (a b : ∀ i, (u i).row) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))
include ha hb

theorem piece (j : ∀ i, Fin ((u i).len (b i))) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (u i).x.reply ((u i).cell (a i) (b i) (j i))) :=
  Restrict.select_word (t := fun i => (u i).table) h.table
    (u := fun i => Star.tag (u i).p (a i)) (v := fun i => (u i).index (b i) (j i))
    (h.tag a ha) (h.index b hb j hj)

theorem forget_cell : Word Γ (fun i => (u i).x.reply ((u i).forget (a i) (b i))) := by
  let n := fun i => (u i).len (b i)
  let z := fun i => (u i).cell (a i) (b i)
  have k := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have vec : Word Γ (fun i => Focus.vector (u i).x.D.base (z i)) := by
    apply Focus.vector_word (c := fun i => (Payload.cosetCodec (u i).x.s).option)
      (v := fun i j => (z i j).map (GeneratorCoset.project (u i).x.D.base.action)) (h.len b hb)
    exact k.piece (fun i => a i.1) (fun i => b i.1) (ha.liftFin n) (hb.liftFin n)
      Sigma.snd (Num.finIndex Γ n)
  apply (Focus.merge (R := fun i => (u i).x.D.base) z h.coord.size vec).congr
  intro i
  dsimp only [z]
  rw [Level.pieces]
  rfl

omit ha hb in
theorem forget : Word Γ (fun i => Focus.grid (u i).x.D.base (u i).forget) := by
  let n := fun i => (u i).m
  let m := fun i : Σ i, Fin (n i) => n i.1
  have k := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have r := k.pull (Δ := (Γ.bindFin n).bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  apply Focus.grid_word (R := fun i => (u i).x.D.base) (M := fun i => (u i).forget) h.count
  exact r.forget_cell (fun i => i.1.2) Sigma.snd ((Num.finIndex Γ n).liftFin m) (Num.finIndex _ m)

end Fields

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
