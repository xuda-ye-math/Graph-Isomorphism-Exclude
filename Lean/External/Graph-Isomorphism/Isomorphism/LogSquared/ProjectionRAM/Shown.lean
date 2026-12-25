module

public import Isomorphism.LogSquared.ProjectionRAM.Induce
public import Isomorphism.SingleExponential.Projection.Chief.Known

@[expose] public section

/-! # Test the factor order only up to the log-squared cutoff -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
structure Shown (Γ : Context α) (x : α → Case) : Prop where
  view : SectionData Γ (fun i => (x i).context)
  degree : Num Γ (fun i => (x i).d)
  gens : PermList Γ (fun i => (x i).t.J.cover.generators.map (x i).t.J.cover.group.subtype)
  work : Num Γ (fun i => (Scales.mk (x i).d).P)

namespace Shown

variable (h : Shown Γ x)

theorem read (x : α → Case) (hn : Num Γ (fun i => (x i).t.J.degree))
    (hg : PermList Γ (fun i => (x i).t.J.cover.generators.map (x i).t.J.cover.group.subtype))
    (hl : First.Quartic.Inflation.Plan.Given Γ (fun i => (x i).B))
    (hu : First.Quartic.Inflation.Plan.Given Γ (fun i => (x i).U))
    (hd : Num Γ (fun i => (x i).d)) (hw : Num Γ (fun i => (Scales.mk (x i).d).P)) : Shown Γ x :=
  ⟨SectionData.read (fun i => (x i).context) hn hl hu
    (First.Quartic.Inflation.Plan.full (J := fun i => (x i).t.J) hn hg),hd,hg,hw⟩

include h

theorem size : Num Γ (fun i => (x i).t.J.degree) := h.view.size

theorem liftFin (n : α → ℕ) : Shown (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.view.liftFin n, h.degree.liftFin n, h.gens.liftFin n, h.work.liftFin n⟩

theorem reindex {β : Type} (e : β → α) : Shown (Γ.reindex e) (fun z => x (e z)) :=
  ⟨h.view.pull e id (fun _ _ => rfl), h.degree.reindex e, h.gens.reindex e, h.work.reindex e⟩

theorem cutoff : Num Γ (fun i => (Scales.mk (x i).d).P ^ sparseExponent orderPower 0) :=
  Cap.fixed_power h.work _

theorem test : Num Γ (fun i => bit (x i).small) :=
  Seed.sectionTest (fun i => (x i).context) (fun i => (x i).seed) h.view.size
    (Seed.relations _ h.view.lower) h.view.roots h.cutoff

theorem numbered (hs : ∀ i, (x i).small) : View Γ (fun i => (x i).context) :=
  ⟨h.view.size,h.view.lower,h.view.marker,h.view.roots,h.view.reps,
    Seed.sectionOrder (fun i => (x i).context) (fun i => (x i).seed) h.view.size
      (Seed.relations _ h.view.lower) h.view.roots h.cutoff hs⟩

end Shown
end Selected

end GI.LogSquared.ProjectionRAM
end
