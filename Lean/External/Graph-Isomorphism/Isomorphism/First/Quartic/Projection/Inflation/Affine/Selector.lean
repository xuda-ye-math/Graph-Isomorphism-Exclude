module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Policy

@[expose] public section

/-!
# Compiling the ordered selector on all positive descent packets

The semantic selector retains a proof in its successful simplicity
case. Both wire representations erase that proof and return the same
single bit. A proper cut retains all the echelon rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.RAM.Quartic GI.Vector.Affine GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ}

theorem Problem.tag_eq (z : Problem i) (q : Decision z.M) :
    z.tag q = decision z.M q := by
  cases q <;> rfl

theorem selector_word {α : Type} {Γ : Context α} (tw : Nonunit.Twist)
    (e : α → Positive i) (hw : Word Γ (fun a => (e a).input)) :
    Word Γ (fun a => (e a).tag ((e a).M.select (e a).hn)) := by
  have h : Data Γ (M := fun a => (e a).M) (fun a => (e a).u) (fun a => (e a).x) :=
    Data.read (Labels.readNat (n := fun a => (e a).N)
      (x := fun a => packet (e a).u (e a).x) hw).2
  exact (h.select tw (fun a => (e a).hn)).congr fun a => ((e a).tag_eq _).symm

theorem policy_selects (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (tw : Nonunit.Twist) : Selects (policy L s) := by
  intro α e k
  exact Flow.word (selector_word tw e (Restrict.input _))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
