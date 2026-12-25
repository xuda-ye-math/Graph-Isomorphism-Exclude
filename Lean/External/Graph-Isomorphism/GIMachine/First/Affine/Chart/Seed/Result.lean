module

public import GIMachine.First.Affine.Chart.Seed.Run
public import GIMachine.First.Affine.Chart.Seed.Order
public import GIMachine.First.Atom.General.Result

@[expose] public section

/-!
# The seed and the order test in the original permutation degree

The general quotient selector supplies the exact lifted element.
No choice of a representative or subgroup order is an input.
-/

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image GI.Tables.Fixed

variable {α : Type} {Γ : Context α}

theorem sectionSeed {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (u : ∀ i, Joint.Section (d i) (s i) (H i)) (hn : Num Γ s)
    (hl : PermList Γ (fun i => (u i).factor.lower.map (u i).base.action))
    (hu : PermList Γ (fun i => (u i).factor.upper.map (u i).base.action)) :
    Scan.Table Γ (fun i => (u i).upperBase.action (u i).seed.g) ∧
      PermList Γ (fun i => (u i).seed.gens.map (u i).upperBase.action) :=
  sectionRun Atom.General.select u hn hl hu

theorem run (z : α → Job) (h : Input Γ z) : Seeded Γ z :=
  runWith Atom.General.select z h

end GI.RAM.First.Affine.Chart.Seed
