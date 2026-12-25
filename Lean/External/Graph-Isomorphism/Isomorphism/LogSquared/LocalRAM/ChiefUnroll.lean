module

public import Isomorphism.LogSquared.LocalRAM.ChiefTape

@[expose] public section

/-! # Exact order and termination of the recorded chain -/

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

theorem run_tape (k : ℕ) (hc : Nat.card w.G ≤ 2^k * Nat.card A.group) :
    tape w.act (BuildChain.run w.D l hl k A hc).chain =
      (List.range k).flatMap (fun j => emit w l hl ((tick w l hl)^[j] A)) := by
  induction k generalizing A with
  | zero =>
    rw [BuildChain.run]
    simp only [Nat.casesAuxOn]
    rw [pow_zero,one_mul] at hc
    exact empty_finish w A (k := 0)
      (A.group.eq_top_of_card_eq (le_antisymm A.group.card_le_card_group hc))
  | succ k ih =>
    rw [BuildChain.run]
    dsimp only
    split
    · rename_i h
      rw [empty_finish,range_stop (tick w l hl) (emit w l hl) _ A
        (stopped w l hl A h) (by simp only [emit,ite_eq_left h])]
    · rename_i h
      rw [range_step (tick w l hl) (emit w l hl),tape,ih]
      rw [moving w l hl A h]
      simp only [emit,ite_eq_right h,moving w l hl A h]
      rfl

end State

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
