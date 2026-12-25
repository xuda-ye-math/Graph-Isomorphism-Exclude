module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Real

@[expose] public section

/-! # The actual installed sites below the width threshold need no refinement input -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters

structure Regular (t : Tag) : Prop where
  zero : t.S.point.val = 0
  single : t.k = 1 → t.part = ⊤
  size : t.k ≤ t.E
  direct : ∀ (b : Short t) (e : t.k ≤ t.E), t.S.refinement = RelativeCosetPlay.direct t b e

theorem regular {v : Diagram} (h : Real v) (j : Fin v.k) (a : (v.F.tags v.ρ j.val).Index) :
    Regular (v.tag j a) :=
  let k := h.standard j a
  ⟨k.zero,k.single,k.size,k.direct⟩

variable {t : α → Tag}

theorem small (h : TagData Γ t) (s : Screen Γ t) (r : ∀ i, Regular (t i))
    (b : ∀ i, Short (t i)) : Profile Γ t :=
  direct_profile h s ((Num.const Γ 0).congr (fun i => (r i).zero.symm)) b
    (fun i => (r i).size) (fun i => (r i).direct (b i) (r i).size)

theorem trivial_site (h : TagData Γ t) (r : ∀ i, Regular (t i)) (one : ∀ i, (t i).k = 1) :
    Profile Γ t := by
  have bound (i : α) : Nat.card (t i).child.action.toPerm.range ≤ 1 := by
    have aux (n : ℕ) (e : n = 1) (S : Subgroup (Perm n)) : Nat.card S ≤ 1 := by
      subst n
      exact (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩).le
    exact aux _ (one i) _
  apply small h (screen_of_whole h.count (h.images (Num.const _ 1) bound)
    (fun i => (r i).single (one i))) r
  intro i
  exact (one i).le.trans (Nat.one_le_pow _ _ (Nat.succ_pos _))

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
