module

public import Isomorphism.LogSquared.RawRAM.Replay
public import Isomorphism.LogSquared.LocalRAM.Upper

@[expose] public section

/-! # The raw affine port reduces to a single uniform rule on simple leaves -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.Large.Linear GI.Faithful.Layer
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section Cursor)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open GI.LogSquared.Wide

/-- The saved word must be obtainable before any stage is selected. The
    rule sees only this word, the stage header, the leaf and the tape. -/
def Leaves (Γ : Formula.Context α) (B : α → Pass.Policy) : Prop :=
  ∃ (E : Rule) (extra : α → Bits), Effective E ∧ Word Γ extra ∧
    ∀ i (u : StageInput) (q : Item u.F u.hd) (a : q.Reply) (s : Script),
      q.Good a → (B i).affine u q a s → Accepts E (extra i) u q a s

theorem player {d : α → ℕ} {B : α → Pass.Policy}
    (scale : Num Γ (fun i => (Scales.mk (d i)).P))
    (upper : ∀ i, (B i).upper = Wire.Exit.accepts (d i)) (leaves : Leaves Γ B) :
    Pass.AffinePlayer Γ B := by
  obtain ⟨E,extra,impl,saved,ok⟩ := leaves
  intro β Δ g inc x screen reached lower top z f s input valid short good
  have eq (i) : (x i).d = d (g i) := by
    obtain ⟨a,t,h⟩ := reached i
    rw [upper] at h
    exact h.1
  have cap : Num Δ (fun i => (Scales.mk (x i).d).P) :=
    (scale.weaken inc).congr fun i => congrArg (fun n => (Scales.mk n).P) (eq i).symm
  let r : β → SeriesRun.Run := fun i => ⟨x i,z i,f i,s i⟩
  have src : Base Δ x (extra ∘ g) := ⟨screen.data,screen.top,cap,saved.weaken inc⟩
  refine SeriesRun.replay impl r src lower top ?_ input
  intro i
  refine ⟨valid i,short i,?_⟩
  intro q hq
  exact ok (g i) (x i) q (f i q) (s i q) (good i q hq).1 (good i q hq).2

end GI.LogSquared.Feedback.RawPlay
end
