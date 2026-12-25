module

public import GIMachine.Quartic.Affine.FieldStep.Criterion
public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.Quartic.Affine.Operators.End
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.First.Affine.Chart.Seed.Prune

@[expose] public section

/-!
# Reading the field-image comparison from a packet

Use the permutation of the product to evaluate a single action matrix.
Two products with each supplied field generator give the test for
deduplication and for later Schreier lookups.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal.FieldStep

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (hu : ∀ a, Function.Injective (u a))
    {B : ∀ a, Subalgebra (ZMod (p a)) (Module.End (ZMod (p a)) (M a).V)}
    (hd : ∀ a, (M a).action.Normalizes (B a)) (c : ∀ a, Coordinates (ZMod (p a)) (B a))
    (hw : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((c a).gens.map Subtype.val)))

include h hu hw

theorem compare_images (g y : ∀ a, (M a).G)
    (hg : Scan.Table Γ (fun a => u a (g a))) (hy : Scan.Table Γ (fun a => u a (y a))) :
    Num Γ (fun a => bit ((SmallImage.regular ((M a).action.fieldAction (hd a))).act 1 (g a) =
      (SmallImage.regular ((M a).action.fieldAction (hd a))).act 1 (y a))) := by
  let z := fun a => g a * (y a)⁻¹
  have hz : Scan.Table Γ (fun a => u a (z a)) := by
    apply Word.congr (hg.mul (hy.inv h.degree) h.degree)
    intro a
    simp only [z,map_mul,map_inv]
  let S := fun a => (M a).action.act (z a)
  have hs := h.endPack S (h.evaluate hu z hz).1
  let l := fun a => (c a).gens.map Subtype.val
  let n := fun a => (l a).length
  let T := fun i : Σ a, Fin (n a) => (l i.1).get i.2
  let h' := h.liftFin n
  have ht := Elimination.all_rows (xs := l) h.endWidth hw
  have left := h'.endMul (fun i => S i.1) T (hs.liftFin n) ht
  have right := h'.endMul T (fun i => S i.1) ht (hs.liftFin n)
  apply (bit_forall (q := fun a j =>
    Elimination.row (M a).coords.endomorphisms.tests (S a * (l a).get j) =
      Elimination.row (M a).coords.endomorphisms.tests ((l a).get j * S a))
    (Elimination.count hw) (equal_num left right)).congr
  exact fun a => congrArg bit (propext (criterion (hd a) (c a) (g a) (y a)).symm)

theorem image_matches :
    Seed.Matches Γ (fun a => SmallImage.regular ((M a).action.fieldAction (hd a)))
      (fun _ => 1) u := by
  intro β Δ e r hr g y hg hy
  exact compare_images (h.pull e r hr) (fun i => hu (e i)) (fun i => hd (e i)) (fun i => c (e i))
    (hw.pull e r hr) g y hg hy

end GI.RAM.First.Quartic.Inflation.Affine.Principal.FieldStep
