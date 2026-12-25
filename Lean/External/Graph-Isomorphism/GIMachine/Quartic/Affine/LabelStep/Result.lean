module

public import GIMachine.Quartic.Affine.LabelStep.Transfer

@[expose] public section

/-!
# The uniform primitive-label restriction

The cardinality of the label type controls the orbit computation.
No direct enumeration is needed here. The child packet uses the
prescribed stabilizer compressor, projected spanning list and
restricted separating forms.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic

namespace LabelStep

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)
    {B : Subalgebra (ZMod p) (Module.End (ZMod p) M.V)}

theorem part_rows (b : Label B) :
    Elimination.rows (M.partCoords b).tests (M.coords.gens.map b.val.val.rangeRestrict) =
      Elimination.rows M.coords.tests (M.coords.gens.map b.val.val) := by
  rw [Elimination.rows, Elimination.rows, List.map_map, List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro y _
  simp only [Function.comp_apply, Elimination.values, Frame.partCoords, List.map_map]
  rfl

end LabelStep

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {B : ∀ a, Subalgebra (ZMod (p a)) (Module.End (ZMod (p a)) (M a).V)}
    [∀ a, Fintype (Label (B a))] [∀ a, Nontrivial (Label (B a))]
    [∀ a, DecidableEq (Label (B a))] [∀ a, DecidableEq (P a)]

theorem labelStep (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hd : ∀ a, (M a).action.Normalizes (B a)) (b : ∀ a, Label (B a))
    (hle : ∀ a, (M a).action.intertwiners ⊤ ≤ B a)
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension)
    (hc : Num Γ (fun a => Fintype.card (Label (B a))))
    (hb : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (b a).val.val)) :
    Recorded Γ u (fun a => (Frame.labelStep (hd a) (b a) (hle a) (hs a) (hn a)).toRestriction) := by
  let r := fun a => (Frame.labelStep (hd a) (b a) (hle a) (hs a) (hn a)).toRestriction
  let l := fun a => (M a).domain.reduce
    (Sift.stabilizerList ((M a).action.onLabels (hd a)) (b a) (M a).gens)
  have hl := LabelStep.stabilizer h v hd b hc hb
  have hp := h.endImages (fun a => (b a).val.val) hb
  refine LabelStep.transfer h v r (fun _ => rfl) ?_ ?_ ?_
  · apply h.width.congr
    intro a
    change _ = ((M a).partCoords (b a)).tests.length
    rw [Frame.partCoords, List.length_map]
  · exact hp.congr fun a => (LabelStep.part_rows (M a) (b a)).symm
  · exact Word.congr hl fun a => congrArg (Codec.permutation (m a)).list.put
      (members (M a) (l a) (u a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Principal
