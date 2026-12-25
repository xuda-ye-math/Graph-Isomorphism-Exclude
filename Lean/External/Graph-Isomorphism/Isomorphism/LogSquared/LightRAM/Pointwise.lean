module

public import Isomorphism.LogSquared.LightRAM.Frame
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Outside
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Calls

@[expose] public section

/-!
# Recovering every supported ambient generator in the two-block numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

namespace Job

variable (x : Job)

abbrev points := back x.N.R.domain x.B.v
abbrev d := x.N.R.positionsDomain

theorem points_faithful : Function.Injective x.points :=
  x.B.v.permCongrHom.injective.comp x.N.R.domain.injective

abbrev view :=
  let := x.N.A.ambientEq
  SelectionRAM.view x.N.R.domain.action x.N.R.domain.injective x.B.v

abbrev basePoints (I : Finset x.N.X) :=
  (x.N.R.positions.filter fun p => decide (p ∉ I)).map x.N.R.domain.anchor

abbrev supported (I : Finset x.N.X) :=
  x.N.A.supported x.N.R.domain x.N.R.positions x.N.R.ambient I

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Visible

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} (h : Visible aux Γ x)
include h

theorem degree : Num Γ (fun i => (x i).N.degree) := h.data.degree
theorem width : Num Γ (fun i => (x i).B.b) := h.data.width
theorem total : Num Γ (fun i => (x i).width) := h.data.total
theorem ordered : ∀ i, Order.HasOrder (x i).x := fun i => (h.valid i).ordered
theorem exposed : Exposed Γ (fun i => (x i).N.R) (fun i => (x i).B.v) := h.panel.input.groups
theorem display : Cover.Input Γ (fun i => (x i).x) := h.panel.input.masks
theorem colors : Cover.Colors Γ (fun i => (x i).x) := h.data.colors
theorem ambient : PermList Γ (fun i => (x i).N.R.ambient.map (x i).amb) := h.data.ambient

theorem points : Word Γ (fun i => Codec.nat.list.put
    ((x i).N.R.domain.points.map fun q => ((x i).B.v q).val)) :=
  SelectionRAM.numbered_points (fun i => (x i).B.v)
    (fun i => (x i).N.R.domain.points) h.width h.ordered

theorem project : Convert Γ (fun i => (x i).amb) (fun i => (x i).points) := by
  refine ⟨h.total,?_⟩
  intro β Δ e r he g hg
  exact Slots.suffix (p := fun z => Ordered.outer (x (e z)).N.A.action (x (e z)).d (g z))
    (h.degree.pull e r he) (h.width.pull e r he) hg

theorem extend : Convert Γ (fun i => (x i).points) (fun i => (x i).amb) :=
  SelectionRAM.recode _ _ (fun i => (x i).points_faithful)
    (fun i => ambient_faithful (x i).N.R (x i).B.v) (fun i => (x i).N.R.ambient)
    (fun i => (x i).N.R.ambient_top) h.width h.total
    (h.project.list _ h.ambient) h.ambient

theorem supported (I : ∀ i, Finset (x i).N.X)
    (u : Shown Γ (fun i => board (x i).x) I) :
    PermList Γ (fun i => ((x i).supported (I i)).map (x i).amb) := by
  have hI := Prime.outside (a := fun i => (x i).x) (B := I) h.exposed u
  have w := Atom.Pointwise.fastPointwise (Γ := Γ) (fun i => (x i).view)
    (fun i => (x i).N.R.ambient) (fun i => (x i).basePoints (I i))
    (fun i => (x i).N.R.domain.points) h.width (h.project.list _ h.ambient) hI h.points
  exact h.extend.list (fun i => (x i).supported (I i)) w

theorem independent (I : ∀ i, Finset (x i).N.X)
    (u : Shown Γ (fun i => board (x i).x) I) :
    PermList Γ (fun i =>
      ((x i).N.A.independent (x i).N.R.domain (x i).N.R.positions (x i).N.R.ambient
        (I i)).map (x i).amb) :=
  h.supported (fun i => (x i).N.A.kept (I i)) (h.colors.kept u)

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
