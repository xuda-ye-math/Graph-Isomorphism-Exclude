module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Point

@[expose] public section

/-! # Construct the direct profile, including the one-point and redundant-link cases -/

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

abbrev Short (t : Tag) := t.k ≤ Wide.width t.x.X.d t.x.X.w

def direct (t : Tag) (b : Short t) (e : t.k ≤ t.E) :=
  Star.direct t.localGroup (Star.onRows t.child.action t.S.part) t.S.point b e

variable {t : α → Tag}

theorem direct_tape (s : Screen Γ t) (pt : Num Γ (fun i => (t i).S.point.val))
    (b : ∀ i, Short (t i)) (e : ∀ i, (t i).k ≤ (t i).E) :
    Word Γ (fun i => tape (t i).localGroup (t i).blank.P.image
      (direct (t i) (b i) (e i)).chain) := by
  let le := fun i => show (fixes (t i)).group ≤ (full (t i)).group from le_top
  have hw (i : α) : (fixes (t i)).group.relIndex (full (t i)).group ≤
      Wide.width (t i).x.X.d (t i).x.X.w :=
    (Star.fixed_step (Star.onRows (t i).child.action (t i).S.part) (t i).S.point []).trans
      ((Nat.card_fin _).le.trans (b i))
  unfold direct Star.direct
  simp only [Star.fixChain]
  exact extend_word (fixed s pt) (fun i => full (t i)) (fun i => (t i).blank.P.image)
    le (top s) hw (fun _ => .full _ rfl) (Word.const _ [])

theorem direct_profile (h : TagData Γ t) (s : Screen Γ t)
    (pt : Num Γ (fun i => (t i).S.point.val)) (b : ∀ i, Short (t i))
    (e : ∀ i, (t i).k ≤ (t i).E)
    (eq : ∀ i, (t i).S.refinement = direct (t i) (b i) (e i)) : Profile Γ t := by
  apply profile h s _ pt
  · apply (direct_tape s pt b e).congr
    intro i
    rw [← eq]
    exact (flatten (t i).localGroup (t i).blank.P.image (t i).localGroup.card
      (t i).S.refinement.chain).symm
  have same : (fun i => leaf (t i)) = (fun i => inner (t i) (fixes (t i))) := by
    funext i
    change inner (t i) (t i).S.refinement.last = _
    rw [eq]
    rfl
  rw [same]
  exact fixed s pt

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
