module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Coefficients
public import GIMachine.First.Image.Conditional
public import GIMachine.Quartic.Elimination.Lift

@[expose] public section

/-!
# A total RAM solver for simultaneous intertwining equations

The machine reads the row count of the extracted basis. If this
count is zero, it writes a zero row of the correct width. Otherwise
it reads the first basis row. Both branches use the same output
encoding, including for an empty list of input pairs.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Intertwiner

open Module GI.FiniteAlgebra
open GI.RAM.Quartic GI.RAM.Formula
open GI.RAM.First.Image

private theorem first_eq {A : Type} [Zero A] {xs : List A} (h : 0 < xs.length) :
    xs.get ⟨0,h⟩ = xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons => rfl

theorem head_word {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {U : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    (xs : ∀ i, List (U i)) (cs : ∀ i, List (U i →ₗ[ZMod (p i)] ZMod (p i)))
    (hc : Num Γ (fun i => (cs i).length))
    (hw : Word Γ (fun i => Elimination.rows (cs i) (xs i))) :
    Word Γ (fun i => Elimination.row (cs i) ((xs i).headD 0)) := by
  let P := fun i => (xs i).length = 0
  apply cases_word (P := P) (bit_isZero (Elimination.count hw))
  · apply ((Elimination.zero_row cs hc).reindex (@Subtype.val α P)).congr
    intro j
    rw [List.length_eq_zero_iff.mp j.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬ P i)
    let pos : ∀ j : {i // ¬ P i}, 0 < (xs (e j)).length :=
      fun j => Nat.pos_of_ne_zero j.property
    have r := Elimination.row_at (Γ := Γ.reindex e) (p := fun j => p (e j))
      (V := fun j => U (e j)) (cs := fun j => cs (e j)) (xs := fun j => xs (e j))
      (i := fun j => ⟨0,pos j⟩) (hc.reindex e) (hw.reindex e) (Num.const _ 0)
    exact r.congr fun j => congrArg (Elimination.row (cs (e j))) (first_eq (pos j))

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {l : ∀ i, List (End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i))} (h : Input Γ a l)

include h in
theorem Input.output : Word Γ (fun i =>
    Elimination.row (a i).endomorphisms.tests (solve (a i) (l i))) :=
  head_word (fun i => basis (a i) (l i)) (fun i => (a i).endomorphisms.tests)
    h.cols h.basis_word

theorem solve_word
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (l : ∀ i, List (End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i)))
    (hp : Num Γ p) (hc : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => Elimination.rows (a i).tests (a i).gens))
    (left : Word Γ (fun i => Elimination.rows (a i).endomorphisms.tests ((l i).map Prod.fst)))
    (right : Word Γ (fun i => Elimination.rows (a i).endomorphisms.tests ((l i).map Prod.snd))) :
    Word Γ (fun i => Elimination.row (a i).endomorphisms.tests (solve (a i) (l i))) :=
  Input.output (a := a) (l := l) ⟨hp,hc,hx,left,right⟩

end GI.RAM.First.Quartic.Inflation.Affine.Intertwiner
