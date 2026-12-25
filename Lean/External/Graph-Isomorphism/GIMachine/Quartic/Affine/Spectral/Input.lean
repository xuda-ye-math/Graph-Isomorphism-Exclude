module

public import GIMachine.Quartic.Affine.Spectral.Problem
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# Computing the prime generators of a displayed spectral problem
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open scoped IsMulCommutative

section

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    {R : α → Type} {rs : ∀ i, List (R i)} {A B : ∀ i, Matrix (R i) (R i) (F i)}

theorem Table.scale (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length))
    {a : ∀ i, F i} (ha : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (a i)))
    (h : Table Γ b rs A) : Table Γ b rs (fun i => a i • A i) := by
  apply Table.make v n
  intro β Δ e inc r s hr hs
  have w := v.weaken inc
  have t := Table.entry (A := fun z => A (e z)) (h.weaken inc) w (n.weaken inc) hr hs
  exact w.mul (fun z => a (e z)) (fun z => A (e z) (r z) (s z)) (ha.weaken inc) t

end

variable {α : Type} {Γ : Context α} {x : α → Problem}

structure Input (Γ : Context α) (x : α → Problem) : Prop where
  field : Nonunit.Visible Γ (fun i => (x i).b)
  size : Num Γ (fun i => (x i).rs.length)
  count : Num Γ (fun i => (x i).xs.length)
  matrix : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ z, (x (e z)).I, At Δ (fun z => (x (e z)).xs) j →
      Table Δ (fun z => (x (e z)).b) (fun z => (x (e z)).rs)
        (fun z => (x (e z)).M (j z))

namespace Input

variable (h : Input Γ x)
include h

theorem generators :
    Word Γ (fun i => rows (x i).c.tests (x i).c.gens) := by
  let l := fun i => (x i).labels
  let m := fun i => (l i).length
  let z := fun w : Σ i, Fin (m i) => (l w.1).get w.2
  let Δ := Γ.bindFin m
  have hz : At Δ (fun w => l w.1) z := ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  have v := h.field.liftFin m
  obtain ⟨a,⟨j,hj,ej⟩⟩ := At.parts (Γ := Δ) (xs := fun w => (x w.1).xs)
    (ys := fun w => (x w.1).scalar.gens) hz v.height
  have b := h.matrix (Δ := Δ) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ (fun w => (z w).1) a
  have f := row_at (Γ := Δ) (p := fun w => (x w.1).p) (V := fun w => (x w.1).F)
    (cs := fun w => (x w.1).scalar.tests) (xs := fun w => (x w.1).scalar.gens)
    v.width v.basis (i := j) hj
  have d := Table.scale (Γ := Δ) (rs := fun w => (x w.1).rs)
    (A := fun w => (x w.1).M (z w).1) v (h.size.liftFin m)
    (a := fun w => (z w).2)
    (f.congr fun w => congrArg (row (x w.1).scalar.tests) (ej w)) b
  have t : Word Δ (fun w => row (x w.1).c.tests ((x w.1).scale (z w))) :=
    Word.congr d fun w => ((x w.1).row_eq ((x w.1).scale (z w))).symm
  apply (map_rows (Γ := Γ) (p := fun i => (x i).p) (V := fun i => (x i).A) (l := l)
    (cs := fun i => (x i).c.tests) (fun i => (x i).scale)
    (productLength h.count h.field.height) t).congr
  intro i
  exact congrArg (rows (x i).c.tests) (x i).gens_eq.symm

end Input
end GI.RAM.Quartic.Spectral

