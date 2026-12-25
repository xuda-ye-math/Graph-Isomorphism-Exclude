module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Paired
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Request

@[expose] public section

/-!
# Lifting a synchronized reply back to the leaf
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open GI.Abelian.Preliminary

namespace Source

variable (s : Source)

def baseView : Atom.View where
  G := s.N.G
  eqG := Classical.typeDecidableEq _
  X := _
  D := s.N.domain
  n := _
  e := s.view.e
  order := by
    change s.N.points.dedup.map _ = _
    rw [List.dedup_eq_self.mpr s.live.nodup]
    exact s.view.points

theorem base_act : s.baseView.act = Jobs.cover s.N := s.view.numbered

abbrev chartView := ShortRead.Pullback.numbered s.Cover.subtype s.Cover.subtype_injective

abbrev obstruction (b : s.Probe) := (s.invisible b).map s.encode

abbrev pulled (b : s.Probe) (c : s.ChartAnswer) : GI.Tables.Answer s.N.G :=
  c.map (pullCoset s.enter s.N.gens (s.obstruction b) s.N.domain (chartDomain s.Cover))

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


variable (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))

include hb

theorem obstruction : PermList Γ
    (fun i => ((u i).obstruction (b i)).map (u i).Cover.subtype) := by
  apply Word.congr (h.invisible b hb)
  intro i
  dsimp only
  have h₁ : ((u i).direct (b i)).view.ρ.toPerm = (u i).Cover.subtype :=
    (u i).task.principal_view (u i).x.F (u i).q.inside (u i).active (u i).x.exact (b i)
  rw [h₁]
  rfl

theorem pulled (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).pulled (b i) (c i))) :=
  Response.pulledVia (fun i => (u i).baseView) (fun i => (u i).chartView)
    (fun i => (u i).N.gens) (fun i => (u i).enter)
    (fun i => (u i).obstruction (b i)) h.leaf.degree h.width
    (fun i => Jobs.cover (u i).N) (fun i => (u i).Cover.subtype)
    (fun i => (u i).base_act) (fun i => ShortRead.Pullback.numbered_act
      (u i).Cover.subtype (u i).Cover.subtype_injective)
    h.leaf.perms h.oldSide (h.obstruction b hb) c hc

end Fields

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


theorem finalReply (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).allowed (w i) (t i) = some (v i))
    (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))
    (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).pulled (b i)
      (((u i).question (v i)).restore (u i).theta ((u i).shifts (v i)) (c i)))) :=
  h.fields.pulled b hb _ (h.restored t ht v hv c hc)

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
