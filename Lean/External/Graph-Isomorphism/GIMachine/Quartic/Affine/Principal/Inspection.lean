module

public import GIMachine.Quartic.Affine.Principal.Record

@[expose] public section

/-!
# Wire format for a layer-center inspection

A single false bit certifies that the center coincides with the
commutant. A strict restriction carries its full child record.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

def inspectCode (u : M.G →* Perm m)
    {B : Subalgebra (ZMod p) (Module.End (ZMod p) M.V)} :
    M.Inspection B → Bits
  | .equal _ => [false]
  | .restrict r => true :: record u r.toRestriction

def Inspects : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)},
    Data Γ u x → (∀ a, Descent.View (M a) (u a)) →
    ∀ (l : ∀ a, List (M a).G) [∀ a, (listGroup (l a)).Normal],
      PermList Γ (fun a => (l a).map (u a)) →
      ∀ (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension),
        Word Γ (fun a => inspectCode (u a) ((M a).inspectLayer (l a) (hs a) (hn a)))

end GI.RAM.First.Quartic.Inflation.Affine.Principal
