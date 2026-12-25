module

public import GIMachine.Quartic.Affine.Inspect.Adjoin
public import GIMachine.Quartic.Affine.Operators.Frame
public import GIMachine.Quartic.Elimination.Project

@[expose] public section

/-!
# Exact centralizer rows in the supplied coordinates

A commutator against every member of the second list is read in
the full ordered probe system. The homogeneous elimination retains
one row per candidate, including zero and dependent rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra

namespace Inspect

variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (a : Coordinates (ZMod p) A) (ys : List A)

def checks : List (A →ₗ[ZMod p] ZMod p) :=
  (ys ×ˢ a.tests).map fun z => z.2.comp (commutatorMap (ZMod p) z.1)

theorem tests_checks : Elimination.tests (checks a ys) = GI.Vector.Affine.Matrix.probes a ys := by
  rw [Elimination.tests,checks,List.map_map]
  rfl

theorem checked (T : A) : Elimination.row (checks a ys) T =
    Coeff.vector (ys ×ˢ a.tests) (fun z => z.2 (z.1*T - T*z.1)) := by
  rw [Elimination.row,Elimination.values,checks,List.map_map]
  rfl

end Inspect

namespace Data

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

theorem endCommutators (ys : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hy : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (ys a)))
    (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.row (Inspect.checks (M a).coords.endomorphisms (ys a)) (T a)) := by
  let cs := fun a => (M a).coords.endomorphisms.tests
  let n := fun a => (ys a).length
  let f := fun a (S : Module.End (ZMod (p a)) (M a).V)
    (c : Module.End (ZMod (p a)) (M a).V →ₗ[ZMod (p a)] ZMod (p a)) =>
      c (S*T a - T a*S)
  apply (Operators.flatten ys cs f h.endWidth ?_).congr
  · exact fun _ => (Inspect.checked ..).symm
  apply Coeff.write_matrix (Elimination.count hy)
  let S := fun z : Σ a, Fin (n a) => (ys z.1).get z.2
  have hs := Elimination.all_rows h.endWidth hy
  have h' := h.liftFin n
  have h₁ := h'.endMul S (fun z => T z.1) hs (ht.liftFin n)
  have h₂ := h'.endMul (fun z => T z.1) S (ht.liftFin n) hs
  exact Elimination.sub_row h'.prime h₁ h₂

set_option maxHeartbeats 520000 in
theorem endCentral (xs ys : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hx : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (xs a)))
    (hy : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (ys a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (GI.Vector.Affine.Matrix.central (M a).coords.endomorphisms (xs a) (ys a))) := by
  let cs := fun a => Inspect.checks (M a).coords.endomorphisms (ys a)
  let ds := fun a => (M a).coords.endomorphisms.tests
  let k := fun a => (xs a).length
  have hc : Num Γ (fun a => (cs a).length) := ((Elimination.count hy).mul h.endWidth).congr
    fun _ => by simp only [cs,Inspect.checks,List.length_map,List.length_product]
  have hv : Word Γ (fun a => Elimination.rows (cs a) (xs a)) := by
    have hw := (h.liftFin k).endCommutators (fun z => ys z.1) (hy.liftFin k)
      (fun z => (xs z.1).get z.2) (Elimination.all_rows (cs := ds) (xs := xs) h.endWidth hx)
    have hm := Elimination.map_rows (I := fun a => Module.End (ZMod (p a)) (M a).V)
      (l := xs) (cs := cs) (fun _ => id) (Elimination.count hx) hw
    exact hm.congr fun _ => by rw [List.map_id]
  apply (Elimination.kernel_with cs ds xs h.prime hc h.endWidth hv hx).congr
  intro a
  dsimp only [cs]
  rw [Inspect.tests_checks]
  rfl

theorem operatorRows :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (M a).operatorRows) := by
  apply h.opRows.congr
  intro a
  simp only [Elimination.rows,GI.Vector.Affine.Frame.operatorRows,GI.Vector.Affine.Frame.opData,
    List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro T _
  simp only [Function.comp_apply,Elimination.values,LinearRight.opCoordinates,LinearRight.opTests,
    Coordinates.endomorphisms,List.map_map]
  rfl

theorem commutingRows :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (M a).commutingRows) :=
  h.endCentral (fun a => (M a).coords.endomorphisms.gens) (fun a => (M a).operatorRows)
    h.endRows h.operatorRows

end Data

end GI.RAM.First.Quartic.Inflation.Affine
