module

public import Isomorphism.LogSquared.RelativeRAM.Power.Image

@[expose] public section

/-! # Aligning an arbitrary labelled level without assuming transitivity -/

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
structure Level where
  x : Fiber
  n : ℕ
  m : ℕ
  ρ : RightAction x.H (Fin n)
  σ : RightAction x.H (Fin m)
  p : Layer ρ σ
  c : Cells x.H n
  fixed : x.denote.ker ≤ ρ.toPerm.ker

namespace Level
variable (u : Level)
abbrev table := packet u.x.D.base u.ρ u.c
abbrev top := header u.x.D.base u.σ
abbrev row := Fin u.m
variable (i j : u.row)
abbrev choice := transporter u.x.D.base u.σ i j
abbrev pair := bundle u.x.D.base u.p i j u.c

end Level

structure Fields (Γ : Formula.Context α) (u : α → Level) : Prop where
  phys : Physical Γ (fun i => (u i).x.X)
  coord : Coordinates Γ (fun i => (u i).x)
  table : Word Γ (fun i => (u i).table.encode)
  labels : Word Γ (fun i => legend (u i).p)

namespace Fields
variable {u : α → Level} (h : Fields Γ u)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Fields Δ (fun i => u (e i)) :=
  ⟨h.phys.pull inc,h.coord.pull inc,h.table.weaken inc,h.labels.weaken inc⟩

theorem top : Word Γ (fun i => (u i).top) := by
  let p := fun i => parentData (u i).x.D.base (u i).p (u i).c
  have w : Word Γ (fun i => (p i).wire) := h.labels.append h.table
  exact (Parent.Data.upper_word w).congr
    (fun i => parent_header (u i).x.D.base (u i).p (u i).c)

theorem count : Num Γ (fun i => (u i).m) :=
  h.labels.headField.congr (fun _ => field_zero _ _)

variable (a b : ∀ i, (u i).row) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))
include ha hb

theorem choice : Word Γ (fun i => (u i).x.reply ((u i).choice (a i) (b i))) :=
  First.Quartic.LowerOps.transport (fun i => (u i).x.D.base) (fun i => (u i).σ)
    (a := a) (b := b) h.coord.size h.count
    (TablesRun.strip_header (p := fun i => columns (u i).x.D.base (u i).σ) h.coord.size h.count h.top) ha hb

theorem bundle_word : Word Γ (fun i => ((u i).pair (a i) (b i)).wire) :=
  (ha.put.append (hb.put.append (h.top.append (h.labels.append h.table)))).congr
    (fun i => (wire_eq (u i).x.D.base (u i).p (a i) (b i) (u i).c).symm)

end Fields

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
