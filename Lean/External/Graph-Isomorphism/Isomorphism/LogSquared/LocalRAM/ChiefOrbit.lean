module

public import Isomorphism.LogSquared.LocalRAM.ChiefAdvance

@[expose] public section

/-! # Padding the chief algorithm at the full subgroup -/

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

section State
variable (w : Atom.View) [Finite w.G] (l : List w.G) (hl : listGroup l = ⊤) (A : Level w)

open scoped _root_.Classical in
def tick : Level w := if h : ⊤ ≤ A.group then A else
  (advance w.D l hl A (fun e => h e.ge)).result.upper

theorem stopped (h : ⊤ ≤ A.group) : tick w l hl A = A := dite_eq_left h

theorem moving (h : ¬ ⊤ ≤ A.group) :
    tick w l hl A = (advance w.D l hl A (fun e => h e.ge)).result.upper :=
  dite_eq_right h

end State

include hn hg hb hs in
theorem full_test : Num Γ (fun i => bit (⊤ ≤ (B i).group)) := by
  apply (hg.included hb hn).congr
  intro i
  rw [listGroup_map,listGroup_map,hs,(B i).generated,
    Subgroup.map_le_map_iff_of_injective (v i).faithful]

variable [∀ i, Finite (v i).G] {c : α → ℕ} (hc : Num Γ c)
    (bound : ∀ i, abelianOrder (v i).G ≤ c i)

include hn hg hb hc bound in
theorem tick_word : Given Γ v (fun i => tick (v i) (s i) (hs i) (B i)) := by
  apply cases_word (P := fun i => ⊤ ≤ (B i).group) (full_test v s hs B hn hg hb)
  · apply Word.congr (Word.reindex hb _)
    intro i
    simp only [Function.comp_apply,stopped _ _ _ _ i.property]
  · let e := @Subtype.val α (fun i => ¬ ⊤ ≤ (B i).group)
    have next := advance_word (fun i => v (e i)) (fun i => s (e i)) (fun i => hs (e i))
      (fun i => B (e i)) (hn.reindex e) (Word.reindex hg e) (Word.reindex hb e)
      (hc.reindex e) (fun i => bound (e i)) (fun i he => i.property he.ge)
    apply Word.congr next
    intro i
    dsimp only [e]
    rw [moving _ _ _ _ i.property]

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
