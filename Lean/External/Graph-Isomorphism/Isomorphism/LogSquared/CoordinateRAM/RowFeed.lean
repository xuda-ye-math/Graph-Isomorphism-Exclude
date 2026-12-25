module

public import Isomorphism.LogSquared.CoordinateRAM.RowShift

@[expose] public section

/-! # Merge a displayed list by evaluating one arbitrary representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

theorem mergeDisplayed {G : α → Type} [∀ b, Group (G b)] {m : α → ℕ}
    (u : ∀ b, G b →* Perm (m b))
    (raw : ∀ b (zs : List (Option (GI.GeneratorCoset (G b)))),
      Listed.Merge.raw (m b) (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (u b))) =
        Solvable.reply (u b) (GI.GeneratorCoset.merge zs))
    (l : ∀ b, List (G b)) (z : ∀ b, G b → Option (GI.GeneratorCoset (G b)))
    (hm : Num Γ m) (hl : PermList Γ (fun b => (l b).map (u b)))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ b, G (e b), Scan.Table Δ (fun b => u (e b) (g b)) →
        Word Δ (fun b => Solvable.reply (u (e b)) (z (e b) (g b)))) :
    Word Γ (fun b => Solvable.reply (u b) (GI.GeneratorCoset.merge ((l b).map (z b)))) := by
  have hn := Atom.Probe.count (l := l) (f := fun b => ⇑(u b)) hl
  have hg := Atom.Probe.entries (l := l) (f := fun b => ⇑(u b)) hl hm
  let n := fun b => (l b).length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine rowMerge u raw l z hm hn ?_
  exact one (Δ := Γ.bindFin n) Sigma.fst inc (fun w => (l w.1).get w.2) hg

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
