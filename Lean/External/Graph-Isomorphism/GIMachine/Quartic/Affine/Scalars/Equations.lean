module

public import GIMachine.Quartic.Affine.Scalars.Slot
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Implement

@[expose] public section

/-!
# The prime-field equations for slot lifts

One equation is read for each spanning operator and each output probe.
The two supplied action matrices give the conjugation in each equation.
The kernel retains the input order, including zero and redundant rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Vector.Coordinates.ChiefSection.Action Module

namespace LiftSystem

variable {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod p) V]
    (ρ : LinearRight (ZMod p) G V) (g : G) (a : Coordinates (ZMod p) (End (ZMod p) V))
    (ys : List (End (ZMod p) V))

def checks : List (End (ZMod p) V →ₗ[ZMod p] ZMod p) :=
  (ys ×ˢ a.tests).map fun z => z.2.comp (difference ρ g z.1)

theorem tests_checks : Elimination.tests (checks ρ g a ys) = liftTests ρ g ys a := by
  rw [Elimination.tests,checks,List.map_map]
  rfl

theorem checked (T : End (ZMod p) V) : Elimination.row (checks ρ g a ys) T =
    Coeff.vector (ys ×ˢ a.tests) (fun z => z.2 (T*z.1 - ρ.onEnd.act g z.1*T)) := by
  rw [Elimination.row,Elimination.values,checks,List.map_map]
  rfl

end LiftSystem

namespace Data

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

variable (g : ∀ a, (M a).G)
    (hg : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests
      ((M a).action.act (g a))))
    (hg' : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests
      ((M a).action.act (g a)⁻¹)))

include hg hg'

set_option maxHeartbeats 620000 in
theorem liftEquations (ys : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hy : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (ys a)))
    (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.row (LiftSystem.checks (M a).action (g a) (M a).coords.endomorphisms (ys a)) (T a)) := by
  let cs := fun a => (M a).coords.endomorphisms.tests
  let n := fun a => (ys a).length
  let f := fun a (S : Module.End (ZMod (p a)) (M a).V)
    (c : Module.End (ZMod (p a)) (M a).V →ₗ[ZMod (p a)] ZMod (p a)) =>
      c (T a*S - (M a).action.onEnd.act (g a) S * T a)
  apply (Operators.flatten ys cs f h.endWidth ?_).congr
  · exact fun _ => (LiftSystem.checked ..).symm
  apply Coeff.write_matrix (Elimination.count hy)
  let S := fun z : Σ a, Fin (n a) => (ys z.1).get z.2
  have hs := Elimination.all_rows h.endWidth hy
  have h' := h.liftFin n
  have hu := h'.endMul (fun z => (M z.1).action.act (g z.1)) S (hg.liftFin n) hs
  have hv := h'.endMul _ (fun z => (M z.1).action.act (g z.1)⁻¹) hu (hg'.liftFin n)
  have hw := h'.endMul _ (fun z => T z.1) hv (ht.liftFin n)
  have ht' := h'.endMul (fun z => T z.1) S (ht.liftFin n) hs
  exact Elimination.sub_row h'.prime ht' hw

set_option maxHeartbeats 720000 in
theorem liftKernel (ys : ∀ a, List (Module.End (ZMod (p a)) (M a).V))
    (hy : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (ys a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (kernelRows (ys a) (liftTests (M a).action (g a) (ys a) (M a).coords.endomorphisms))) := by
  let cs := fun a => LiftSystem.checks (M a).action (g a) (M a).coords.endomorphisms (ys a)
  let ds := fun a => (M a).coords.endomorphisms.tests
  let k := fun a => (ys a).length
  have hc : Num Γ (fun a => (cs a).length) := ((Elimination.count hy).mul h.endWidth).congr
    fun _ => by simp only [cs,LiftSystem.checks,List.length_map,List.length_product]
  have hv : Word Γ (fun a => Elimination.rows (cs a) (ys a)) := by
    have hw := (h.liftFin k).liftEquations (fun z => g z.1) (hg.liftFin k)
      (hg'.liftFin k) (fun z => ys z.1) (hy.liftFin k)
      (fun z => (ys z.1).get z.2) (Elimination.all_rows (cs := ds) (xs := ys) h.endWidth hy)
    have hm := Elimination.map_rows (I := fun a => Module.End (ZMod (p a)) (M a).V)
      (l := ys) (cs := cs) (fun _ => id) (Elimination.count hy) hw
    exact hm.congr fun _ => by rw [List.map_id]
  apply (Elimination.kernel_with cs ds ys h.prime hc h.endWidth hv hy).congr
  intro a
  dsimp only [cs]
  rw [LiftSystem.tests_checks]

end Data

end GI.RAM.First.Quartic.Inflation.Affine
