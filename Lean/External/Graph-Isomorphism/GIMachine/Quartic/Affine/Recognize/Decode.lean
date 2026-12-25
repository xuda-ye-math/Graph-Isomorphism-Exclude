module

public import GIMachine.Quartic.Affine.Recognize.Frame
public import GIMachine.Quartic.Affine.Seed.Input
public import GIMachine.First.Affine.Chart.Letters.Decode

@[expose] public section

/-!
# Lifting the automorphism used by the letter decoder

The conjugating element is read once in the original numbering. The
lift remains available under every loop context of the decoder.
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

private theorem perm_eq (F : Letters.Frame) (u : MulAut F.T) :
    F.perm u = ((GI.Tables.Label.Decode.decode ((by decide : 7 ≤ 9).trans F.z.size.1)).comp
      (MulAut.congr F.z.recognize).toMonoidHom) u := by
  rw [MonoidHom.comp_apply,Letters.Frame.perm]
  apply congrArg (GI.Tables.Label.Decode.decode _)
  apply MulEquiv.ext
  intro z
  rfl

include h

theorem recognition_lift (i : ∀ a, (w a).Index) (hc : ∀ a, (w a).Large (i a))
    (g : ∀ a, (w a).labels.stabilizer (i a)) (hg : Scan.Table Γ (fun a => u a (g a).val)) :
    Letters.Lifted Γ (fun a => frame (w a) (i a) (hc a))
      (fun a => turn (w a) (i a) (g a)) := by
  have ht : Scan.Table Γ (fun a => (M a).numbered.toPerm (g a).val) :=
    Word.congr hg fun a => table (h.view a).some (g a).val
  intro β Δ e r hr y hy
  have hn := h.card.pull e r hr
  have t : Scan.Table Δ (fun z => (M (e z)).numbered.toPerm (g (e z)).val) :=
    Word.pull ht e r hr
  apply Word.congr ((t.mul hy hn).mul (t.inv hn) hn)
  intro z
  exact congrArg (Codec.permutation _).put
    (turn_act (w (e z)) (i (e z)) (hc (e z)) (g (e z)) (y z)).symm

theorem recognition_decode (i : ∀ a, (w a).Index) (hc : ∀ a, (w a).Large (i a))
    (ready : Letters.Ready Γ (fun a => frame (w a) (i a) (hc a)))
    (g : ∀ a, (w a).labels.stabilizer (i a)) (hg : Scan.Table Γ (fun a => u a (g a).val)) :
    Scan.Table Γ (fun a => ((w a).recognize (i a) (hc a)).letters
      ((w a).conjugation (i a) (g a))) := by
  have r := ready.decode
    (fun a => (w a).conjugation (i a) (g a)) (fun a => turn (w a) (i a) (g a))
    (fun a => turn_project (w a) (i a) (hc a) (g a)) (h.recognition_lift i hc g hg)
  apply Word.congr r
  intro a
  exact congrArg (Codec.permutation _).put
    (perm_eq (frame (w a) (i a) (hc a)) ((w a).conjugation (i a) (g a)))

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
