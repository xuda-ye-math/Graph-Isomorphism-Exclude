module

public import GIMachine.Quartic.Affine.Recognize.Decode
public import GIMachine.First.Affine.Chart.Letters.Marker
public import Isomorphism.Quartic.Affine.Recognize.Candidates

@[expose] public section

/-!
# Natural letters of an affine seed

The input supplies the ordered section, the distinguished seed and its
factor generators. The large-factor promise is used only for correctness.
The size and the complete permutation table are computed in the original
context, without a separate group-order input.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart

namespace Input

open Recognition

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {w : ∀ a, (x a).Seed} (h : Input Γ u x w)

include h

theorem recognition_ready (i : ∀ a, (w a).Index) (hd : Num Γ d)
    (hl : PermList Γ (fun a => ((w a).factorGens (i a)).map (u a)))
    (hc : ∀ a, (w a).Large (i a)) :
    Letters.Ready Γ (fun a => frame (w a) (i a) (hc a)) := by
  refine Letters.ready Locate.candidatesComputer _ (fun _ => rfl) (fun _ => rfl)
    h.card hd ?_ ?_
  · exact Word.congr hl fun a => generators (w a) (i a) (hc a) (h.view a).some
  · exact Word.congr h.lo fun a => kernel (w a) (i a) (hc a) (h.view a).some

variable (hd : Num Γ d)
    (hl : PermList Γ (fun a => ((w a).factorGens ((w a).label 1)).map (u a)))
    (hc : ∀ a, (w a).Large ((w a).label 1))

include hd hl

theorem recognize_size :
    Num Γ (fun a => ((w a).recognize ((w a).label 1) (hc a)).n) :=
  (h.recognition_ready (fun a => (w a).label 1) hd hl hc).count

theorem recognize_loop (g : ∀ a, (w a).labels.stabilizer ((w a).label 1))
    (hg : Scan.Table Γ (fun a => u a (g a).val)) :
    Scan.Table Γ (fun a => ((w a).recognize ((w a).label 1) (hc a)).letters
      ((w a).conjugation ((w a).label 1) (g a))) := by
  let i := fun a => (w a).label 1
  exact h.recognition_decode i hc (h.recognition_ready i hd hl hc) g hg

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
