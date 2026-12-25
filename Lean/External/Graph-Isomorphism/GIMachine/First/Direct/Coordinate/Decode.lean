module

public import GIMachine.First.Direct.Coordinate.Letters
public import GIMachine.First.Affine.Chart.Letters.Decode

@[expose] public section

/-!
# Decoding the effect of a visible normalizer

The formula for the lift is a conjugation on the original faithful
domain. It commutes with all further loop and branch contexts of the
three-cycle comparison.
-/

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {a : ℕ}
    (u : ∀ i, Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)
    (hd : ∀ i, 5 ≤ d i) (bound : ∀ i, Simple.ExceptionalOrder.{0} (d i) a)
    (hl : ∀ i, ¬ (w i).order ≤ (Scales.mk (d i)).P ^ Simple.sparseExponent a 0)

theorem lifted (hn : Num Γ s) (g : ∀ i, H i)
    (hg : Scan.Table Γ (fun i => (u i).base.action (g i)))
    (hf : ∀ i, (w i).moved (g i) = (w i).T) :
    Affine.Chart.Letters.Lifted Γ (fun i => frame (w i) (hd i) (bound i) (hl i))
      (fun i => turnLift (w i) (g i) (hf i)) := by
  intro β Δ e r hr y hy
  have n := hn.pull e r hr
  have t : Scan.Table Δ (fun i => (u (e i)).base.action (g (e i))) := Word.pull hg e r hr
  let z : ∀ i, (w (e i)).K := y
  have v : Scan.Table Δ (fun i => (u (e i)).base.action (z i).val.val) := by
    apply Word.congr hy
    intro i
    exact congrArg (Codec.permutation _).put
      (frame_act (w (e i)) (hd (e i)) (bound (e i)) (hl (e i)) (z i))
  apply Word.congr (((t.inv n).mul v n).mul t n)
  intro i
  exact congrArg (Codec.permutation _).put
    ((frame_act (w (e i)) (hd (e i)) (bound (e i)) (hl (e i)) _).trans
      (lift_action (w (e i)) (g (e i)) (hf (e i)) (z i))).symm

theorem readable_letters
    (h : Affine.Chart.Letters.Ready Γ (fun i => frame (w i) (hd i) (bound i) (hl i))) :
    Readable Γ (fun i => letterRule (w i) (hd i) (bound i) (hl i)) := by
  intro β Δ e r hr g hg hf
  have m := h.pull (Δ := Δ) e r hr
  exact m.decode (fun i => Affine.Chart.Transport.turn (w (e i)) (g i) (hf i))
    (fun i => turnLift (w (e i)) (g i) (hf i))
    (fun i => turn_project (w (e i)) (hd (e i)) (bound (e i)) (hl (e i)) (g i) (hf i))
    (lifted (fun i => u (e i)) (fun i => w (e i)) (fun i => hd (e i))
      (fun i => bound (e i)) (fun i => hl (e i)) m.size g hg hf)

end GI.RAM.First.Direct.Coordinate
