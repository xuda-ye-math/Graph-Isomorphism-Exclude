module

public import Isomorphism.LogSquared.LocalRAM.ChiefDecision

@[expose] public section

/-! # From the preliminary head to one actual chief step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

variable [∀ i, Finite (v i).G] {c : α → ℕ} (hc : Num Γ c)
    (bound : ∀ i, abelianOrder (v i).G ≤ c i)

include hn hg hb hc bound in
theorem refine_word (Z : ∀ i, (B i).Head)
    (hz : Given Γ v (fun i => (Z i).upper)) :
    Given Γ v (fun i => (refineHead (v i).D (s i) (hs i) (B i) (Z i)).result.upper) := by
  have der := derivedOver v s hs B _ hn hg hb hz
  have h := included v (fun i => (Z i).upper) _ hn hz der
  apply cases_word (P := perfect v s hs B Z) h
  · apply Word.congr (Word.reindex hz _)
    intro i
    dsimp only [Function.comp_apply]
    rw [upper_yes v s hs B Z i.val i.property]
  · let e := @Subtype.val α (fun i => ¬ perfect v s hs B Z i)
    have words := roster (fun i => v (e i)) (fun i => B (e i)) (fun i => (Z (e i)).upper)
      (hn.reindex e) (Word.reindex hb e) (Word.reindex hz e) (hc.reindex e)
      (fun i => (Z (e i)).strict.le)
      (fun i => (ceiling v s hs B Z (e i) i.property).trans (bound (e i)))
    have out := scan_word (fun i => v (e i)) (fun i => s (e i)) (fun i => hs (e i))
      (fun i => B (e i)) (fun i => (Z (e i)).upper) (hn.reindex e) (Word.reindex hg e)
      (Word.reindex hb e) (Word.reindex hz e)
      (fun i => (representatives (v (e i)).D (B (e i)) (Z (e i)).upper
        (Z (e i)).strict.le).reps) words
    apply Word.congr out
    intro i
    dsimp only [e]
    rw [upper_no v s hs B Z i.val i.property]

include hn hg hb hc bound in
theorem advance_word (h : ∀ i, (B i).group ≠ ⊤) :
    Given Γ v (fun i => (advance (v i).D (s i) (hs i) (B i) (h i)).result.upper) :=
  refine_word v s hs B hn hg hb hc bound
    (fun i => (B i).oneStep (v i).D (s i) (hs i) (h i))
    (oneStep v s hs B h hn hg hb).1

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
