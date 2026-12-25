module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Window

@[expose] public section

/-!
# Building the paired call of a selected chart

Once the top test succeeds, both images have the same window.
The newly formed domain uses a reduced list of equal-top pairs.
Neither the common subgroup nor its elements are external inputs.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.Quartic.Focus

namespace Layer

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q) (M : x.X.Lift)
    (hs : x.sameTop U M = true)

theorem agree (hs : x.sameTop U M = true) :
    x.Xtop (x.matched M) = x.Xtop x.X.r.second :=
  (Match.common_iff _ _ _ _ _).mp hs

abbrev leftPanel (hs : x.sameTop U M = true) := x.motion.panel (x.agree U M hs)
abbrev rightPanel := x.motion.panel (A := Match.side x.q x.X.r.second) rfl

abbrev pair (hs : x.sameTop U M = true) :=
  (x.leftPanel U M hs).paired x.rightPanel
    (x.presentation U (x.matched M)) (x.presentation U x.X.r.second) (x.upper U x.X.r.second)

abbrev shift := (x.markMap x.X.r.second.rep)⁻¹

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h

theorem shift : Scan.Table Γ (fun i => (x i).shift) :=
  (h.mark (fun i => (x i).X.r.second.rep) h.data.coset.2).inv (h.size.mul h.width)

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM

variable (hs : ∀ i, (x i).sameTop (U i) (M i) = true)

theorem panels (hd : Num Γ (fun i => (x i).d)) :
    Panels Γ (fun i => (x i).leftPanel (U i) (M i) (hs i)) (fun i => (x i).rightPanel)
      (fun i => (x i).presentation (U i) ((x i).matched (M i)))
      (fun i => (x i).presentation (U i) (x i).X.r.second)
      (fun i => (x i).upper (U i) (x i).X.r.second) := by
  let S := fun i => (x i).matched (M i)
  let T := fun i => (x i).X.r.second
  have hv := h.matched_generators M hM
  have hw := h.data.coset.1
  have he := fun i => (x i).agree (U i) (M i) (hs i)
  exact ⟨hd,h.panel_top U hu S hv T he,h.panel_top U hu T hw T (fun _ => rfl),
    h.panel_moves U hu S hv T he,h.panel_moves U hu T hw T (fun _ => rfl),
    h.upper U hu T hw,h.incidence⟩

theorem pair (hd : Num Γ (fun i => (x i).d)) :
    PairData Γ (fun i => (x i).pair (U i) (M i) (hs i)) :=
  (h.panels U hu M hM hs hd).data

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

