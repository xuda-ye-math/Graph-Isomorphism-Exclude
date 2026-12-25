module

public import GIMachine.Quartic.Affine.Nonunit.Central
public import GIMachine.Quartic.Affine.Nonunit.Find
public import GIMachine.Quartic.Elimination.Reduce
public import GIReduce.Algebra.Finite.Nonunit.Center

@[expose] public section

/-!
# The first row extending a commuting space

Every candidate is reduced against the old list. The first nonzero
remainder determines which original row, if any, is prepended.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra Formula Elimination First.Image

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b) (s : ∀ a, List (A a))
    (hs : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests (s a)))
include h hs

set_option maxHeartbeats 600000 in
theorem candidate :
    Word Γ (fun a => result (Coordinates.fromBasis (b a)).tests
      (GI.FiniteAlgebra.Nonunit.candidate (b a) (s a))) := by
  let d := fun a => Coordinates.fromBasis (b a)
  let cs := fun a => (d a).tests
  let xs := fun a => GI.FiniteAlgebra.centralRows (b a) (s a).get
  let k := fun a => (xs a).length
  let q := fun a (x : A a) =>
    let _ := (d a).decEq
    decide (GI.FiniteAlgebra.reduceRows (s a) (cs a) x ≠ 0)
  have hx : Word Γ (fun a => rows (cs a) (xs a)) :=
    h.centralRows (t := fun a => (s a).length) (fun a => (s a).get)
      (hs.congr fun a => by rw [List.map_get_finRange])
  have hy := Elimination.reduceRows (Γ := Γ.bindFin k)
    (p := fun z => p z.1) (V := fun z => A z.1) (fun z => cs z.1) (fun z => s z.1)
    (fun z => (xs z.1).get z.2) (h.prime.liftFin k) (h.width.liftFin k)
    (hs.liftFin k) (all_rows h.width hx)
  apply findRow (cs := cs) xs q h.width hx
  apply (bit_not (is_zero (Γ := Γ.bindFin k) (p := fun z => p z.1) (V := fun z => A z.1)
    (fun z => d z.1) _ hy)).congr
  intro z
  simp only [q,decide_eq_true_eq,ne_eq]

theorem extend :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((GI.FiniteAlgebra.Nonunit.candidate (b a) (s a)).toList ++ s a)) := by
  apply by_result _ (h.candidate s hs)
  · intro β e he
    apply (hs.reindex e).congr
    intro z
    rw [he z]
    rfl
  · intro β e x he hx
    apply (append_rows (singleton hx) (hs.reindex e)).congr
    intro z
    rw [he z]
    rfl

end GI.RAM.Quartic.Nonunit.Visible
