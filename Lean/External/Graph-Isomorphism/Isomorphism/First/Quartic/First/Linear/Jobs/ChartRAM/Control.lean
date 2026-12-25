module

public import Isomorphism.LogSquared.CoreRAM.Alphabet
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Layer
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Maximum

@[expose] public section

/-!
# All three product lists of a selected chart

Use the original denominator in each row. Its successful test gives
one board and its simple projections. The same board computes both
the center list and the centralizer list. The maximum number of marks
is obtained by a scan of these boards.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central


structure Control {α : Type} (Γ : Context α) (x : α → Layer) : Prop where
  data : Data Γ (fun i => (x i).X)
  mask : ∀ i, (x i).X.MaskSpec
  work : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (x i).d)

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h


theorem liftFin (n : α → ℕ) : Control (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.data.liftFin n,fun z => h.mask z.1,h.work.liftFin n⟩

theorem reindex (e : β → α) : Control (Γ.reindex e) (fun z => x (e z)) :=
  ⟨h.data.reindex e,fun z => h.mask (e z),h.work.reindex e⟩

theorem size : Num Γ (fun i => (x i).size) :=
  h.data.rowCount.congr (fun i => (x i).count)

theorem ready (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    Heavy.Ready Γ (fun i => (x i).X.onKernel (h.mask i)) (fun i => (x i).board (a i))
      (fun i => (x i).d) :=
  ⟨h.data.prepared h.mask a ha (fun i => (x i).board (a i))
     (fun i => (x i).valid.prepare_eq (x i).accepted (a i)),
   h.data.degree,h.work,fun i => (x i).simple_embeds (a i)⟩

theorem width : Num Γ (fun i => (x i).width) := by
  let n := fun i => (x i).X.C.rows.length
  let row := fun i (a : Fin (n i)) => (x i).X.C.rows.get a
  have ht := (h.liftFin n).ready (fun z => row z.1 z.2) h.data.row_index
  apply maximum h.data.rowCount (fun i a => ((x i).board (row i a)).points.length) ht.length
  intro i b
  refine ⟨fun hb a => ((x i).valid.mark_le (x i).accepted _).trans hb,fun hb => ?_⟩
  apply (x i).valid.markWidth_le (x i).accepted
  intro j
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ((x i).X.C.complete j)
  exact hb k

theorem centers : PermList Γ
    (fun i => ((x i).X.C.computed.centers (x i).X.C).map (x i).X.cover) := by
  let n := fun i => (x i).X.C.rows.length
  let a := fun z : Σ i, Fin (n i) => (x z.1).X.C.rows.get z.2
  have ht := (h.liftFin n).ready a h.data.row_index
  apply h.data.combine h.mask (fun i => (x i).X.C.computed.center)
  apply Word.congr (ht.toPrepared.inner ht.degree)
  intro z
  dsimp only
  rw [(x z.1).center]
  rfl

theorem action : PermList Γ
    (fun i => ((x i).X.C.computed.action (x i).X.C).map (x i).X.cover) := by
  let n := fun i => (x i).X.C.rows.length
  let a := fun z : Σ i, Fin (n i) => (x z.1).X.C.rows.get z.2
  have ht := (h.liftFin n).ready a h.data.row_index
  apply h.data.combine h.mask (fun i => (x i).X.C.computed.centralizer)
  apply Word.congr (ht.ambient (fun z => (x z.1).X.C.kernel) (h.data.kernel.liftFin n))
  intro z
  dsimp only
  rw [(x z.1).centralizer]
  rfl

theorem residual : PermList Γ (fun i => (x i).X.C.residual.map (x i).X.cover) :=
  h.data.residual h.mask

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

