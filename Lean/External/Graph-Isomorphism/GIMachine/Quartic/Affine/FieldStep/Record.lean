module

public import GIMachine.Quartic.Affine.FieldStep.Matches
public import GIMachine.Quartic.Affine.FieldStep.Kernel
public import GIMachine.Quartic.Affine.Principal.Field

@[expose] public section

/-!
# The strict restriction for a larger normalized field

The packet gives the affine frame and spanning matrices for the
normalized field. Both the kernel generators and the matrices of the
child are computed from these data.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem fieldStep (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    {B : ∀ a, Subalgebra (ZMod (p a)) (Module.End (ZMod (p a)) (M a).V)}
    (hd : ∀ a, (M a).action.Normalizes (B a)) (hf : ∀ a, IsField (B a))
    (hlt : ∀ a, (M a).action.intertwiners ⊤ < B a)
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension)
    (c : ∀ a, Coordinates (ZMod (p a)) (B a))
    (hw : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((c a).gens.map Subtype.val))) :
    Recorded Γ u (fun a =>
      (Frame.fieldStep (hd a) (hf a) (hlt a) (hs a) (hn a) (c a)).toRestriction) := by
  let _ : ∀ a, DecidableEq (B a ≃ₐ[ZMod (p a)] B a) := fun a => Frame.decideAutomorphism (c a)
  let q := fun a => (M a).action.fieldAction (hd a)
  let hb := fun a => Frame.field_image_size (hd a) (hf a) (hlt a) (hs a) (hn a)
  let l := fun a => SmallImage.kernel (q a) (M a).gens (M a).generated (M a).dimension
    (hb a) (M a).domain
  have hl := FieldStep.kernel h q hb
    (FieldStep.image_matches h (fun a => (v a).faithful) hd c hw) v
  exact field_record h l hl v hd (fun a => SmallImage.kernel_eq _ _ _ _ _ _)
    (fun a => SmallImage.kernel_short _ _ _ _ _ _) hf hlt hs hn

end GI.RAM.First.Quartic.Inflation.Affine.Principal
