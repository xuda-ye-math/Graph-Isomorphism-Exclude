module

public import GIMachine.Quartic.Affine.Change.Coordinates
public import GIMachine.Quartic.Elimination.Reduce

@[expose] public section

/-!
# Writing quotient rows from the parent packet

The public cut is supplied through its values on all separating forms.
The same pivot sequence yields the reduced representative of each
vector, including vectors which reduce to zero.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (c : ∀ a, Coordinates (ZMod (p a)) (V a)) (rs : ∀ a, List (V a))

theorem project_one (v : ∀ a, V a) (hp : Num Γ p)
    (hc : Num Γ (fun a => (c a).tests.length))
    (hrs : Word Γ (fun a => Elimination.rows (c a).tests (rs a)))
    (hv : Word Γ (fun a => Elimination.row (c a).tests (v a))) :
    Word Γ (fun a => Elimination.row ((c a).outside (rs a)).tests
      ((rowSpan (ZMod (p a)) (rs a)).mkQ (v a))) := by
  have h := Elimination.reduceRows (fun a => (c a).tests) rs v hp hc hrs hv
  exact h.congr fun a => (outside_row (c a) (rs a) (v a)).symm

theorem project_many (xs : ∀ a, List (V a)) (hp : Num Γ p)
    (hc : Num Γ (fun a => (c a).tests.length))
    (hrs : Word Γ (fun a => Elimination.rows (c a).tests (rs a)))
    (hx : Word Γ (fun a => Elimination.rows (c a).tests (xs a))) :
    Word Γ (fun a => Elimination.rows ((c a).outside (rs a)).tests
      ((xs a).map (rowSpan (ZMod (p a)) (rs a)).mkQ)) := by
  let n := fun a => (xs a).length
  have rows := Elimination.all_rows hc hx
  have reduced := project_one (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => V z.1) (fun z => c z.1) (fun z => rs z.1)
    (fun z => (xs z.1).get z.2) (hp.liftFin n) (hc.liftFin n) (hrs.liftFin n) rows
  exact Elimination.map_rows (p := p) (V := fun a => V a ⧸ rowSpan (ZMod (p a)) (rs a))
    (cs := fun a => ((c a).outside (rs a)).tests) (l := xs)
    (fun a => (rowSpan (ZMod (p a)) (rs a)).mkQ) (Elimination.count hx) reduced

end GI.RAM.First.Quartic.Inflation.Affine.Change
