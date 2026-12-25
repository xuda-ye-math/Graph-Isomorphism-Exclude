module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Recover
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.Reached

@[expose] public section

/-!
# A single joint row for two correlated inputs

In an attachment both cosets are already available. Keep their full
joint mark actions and merge the active positions into one row. The
upper action on this row is trivial even when its top group is large.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM.Quartic.Focus
open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Layer

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q)

abbrev initial := firstCopy x.X.r
abbrev jointCommon := Match.common U x.q x.initial x.X.r.second x.π

theorem agrees (hs : x.jointCommon U = true) : x.Xtop x.initial = x.Xtop x.X.r.second :=
  (Match.common_iff _ _ _ _ _).mp hs

abbrev panelA (hs : x.jointCommon U = true) := GeneralPair.merge (x.motion.panel (x.agrees U hs))
abbrev panelB := GeneralPair.merge x.rightPanel

abbrev joint (hs : x.jointCommon U = true) :=
  (x.panelA U hs).paired x.panelB
    (x.presentation U x.initial) (x.presentation U x.X.r.second) (x.upper U x.X.r.second)

end Layer

namespace Control

variable {α : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)
include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

theorem jointCommon :
    Num Γ (fun i => bit ((x i).jointCommon (U i) = true)) := by
  have hl := h.projection U hu (fun i => (x i).initial) h.data.first
  have hr := h.projection U hu (fun i => (x i).X.r.second) h.data.coset.1
  have ht := h.data.topDegree
  apply (bit_and (hl.included hr ht) (hr.included hl ht)).congr
  intro i
  simp only [Layer.jointCommon,Match.common_iff,← le_antisymm_iff,(x i).top_group,
    Subgroup.map_le_map_iff_of_injective (U i).injective]

theorem joint_rows :
    Column Γ (fun i => (x i).upper (U i) (x i).X.r.second)
      (fun i => (GeneralPair.window ((x i).Xtop (x i).X.r.second)
        ((x i).size * (x i).width)).rows) := by
  let S := fun i => (x i).X.r.second
  let V := fun i => (x i).upper (U i) (S i)
  have ht := h.upper U hu S h.data.coset.1
  have hw := SumRows.ones (fun i => (V i).gens) (Num.const Γ 1)
    (Atom.Probe.count (l := fun i => (V i).gens) (f := fun i => (V i).action) ht.source)
  refine ⟨ht.degree,Num.const Γ 1,ht.source,Word.congr hw ?_⟩
  intro i
  apply congrArg (Codec.permutation 1).list.put
  apply List.map_congr_left
  intro a _
  rfl

omit hu in
theorem joint_incidence :
    Word Γ (fun i => (List.ofFn fun j : Fin 1 => List.ofFn fun _ : Fin ((x i).size * (x i).width) =>
      decide ((0 : Fin 1) = j) && true).flatten) := by
  apply square (f := fun _ j _ => decide ((0 : Fin 1) = j) && true)
    (Num.const Γ 1) (h.size.mul h.width)
  apply (Num.const _ 1).congr
  intro z
  exact (bit_true (by simp [Subsingleton.elim (0 : Fin 1) z.1.2])).symm

variable (hs : ∀ i, (x i).jointCommon (U i) = true)

theorem joint_panels (hd : Num Γ (fun i => (x i).d)) :
    Panels Γ (fun i => (x i).panelA (U i) (hs i)) (fun i => (x i).panelB)
      (fun i => (x i).presentation (U i) (x i).initial)
      (fun i => (x i).presentation (U i) (x i).X.r.second)
      (fun i => (x i).upper (U i) (x i).X.r.second) := by
  let S := fun i => (x i).initial
  let T := fun i => (x i).X.r.second
  have hv := h.data.first
  have hw := h.data.coset.1
  have he := fun i => (x i).agrees (U i) (hs i)
  exact ⟨hd,h.panel_top U hu S hv T he,h.panel_top U hu T hw T (fun _ => rfl),
    h.panel_moves U hu S hv T he,h.panel_moves U hu T hw T (fun _ => rfl),
    h.joint_rows U hu,h.joint_incidence⟩

theorem joint (hd : Num Γ (fun i => (x i).d)) :
    PairData Γ (fun i => (x i).joint (U i) (hs i)) :=
  (h.joint_panels U hu hs hd).data

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM
