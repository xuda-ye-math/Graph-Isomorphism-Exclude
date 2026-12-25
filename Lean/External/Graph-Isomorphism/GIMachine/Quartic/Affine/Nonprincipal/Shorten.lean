module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.First.Atom.Probe.Lists

@[expose] public section

/-!
# Shortening an affine transporter on its original domain

Keep the absence bit and the representative. On a successful
reply compress only the generator list in the supplied numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image Atom Solvable

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (r : ∀ a, Option (GeneratorCoset (v a).G))

theorem shorten (hn : Num Γ (fun a => (v a).n))
    (hr : Word Γ (fun a => reply (v a).act (r a))) :
    Word Γ (fun a => reply (v a).act
      ((r a).map fun z => ⟨(v a).D.reduce z.generators,z.rep⟩)) := by
  obtain ⟨hl,ht⟩ := parts (fun a => (v a).act) r hn hr
  have hg := Probe.short v (fun a => generators (r a)) hn hl
  apply (Word.iteEq (absent (fun a => (v a).act) r hr) (Num.const Γ 1)
    (Word.bit Γ false) ((Word.bit Γ true).append (Word.append hg ht))).congr
  intro a
  dsimp only
  cases r a with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some b =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
    rfl

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
