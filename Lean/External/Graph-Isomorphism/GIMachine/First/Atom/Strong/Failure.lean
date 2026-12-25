module

public import GIMachine.First.Atom.Strong.Levels
public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# Testing one proposed residual

The fallback representative can be the identity. Comparing its actual
image with that of the candidate handles both this fallback and a
genuine match at the base point.
-/

namespace GI.RAM.First.Atom.Strong

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X) (g : ∀ a, (v a).G)

theorem failure_list (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a => (failure (v a) (s a) (x a) (g a)).toList.map (v a).act) := by
  let R := fun a => Sift.orbitReps (v a).D.ρ (x a) (s a)
  let r := fun a => Sift.representative (v a).D.ρ (x a) (R a) (g a)
  have hu := Probe.representative v R x g hn (Probe.orbit v s x hn hs hx) hx hg
  have hr := Probe.move v x r hn hx hu
  have hy := Probe.move v x g hn hx hg
  have empty := PermList.empty (Γ := Γ) fun a => (v a).n
  apply (Word.iteEq hr hy empty (empty.cons hg)).congr
  intro a
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, r, R, failure]
  split <;> rfl

end GI.RAM.First.Atom.Strong

