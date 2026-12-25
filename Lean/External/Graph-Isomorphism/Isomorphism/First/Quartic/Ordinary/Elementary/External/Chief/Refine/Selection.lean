module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Rows
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import GIMachine.Quartic.Affine.Twisted.Complete
public import GIMachine.Quartic.Affine.Nonunit.Witness

@[expose] public section

/-!
# Calling the exact invariant-subspace selector

The auxiliary affine packet has the zero cocycle and target. Its
action is the conjugation action visible on the current quotient.
For a proper cut we also read the particular row used for descent.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief


def zeroJob {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d) : Job M :=
  ⟨fun _ => 0,fun _ _ => by simp,0⟩

open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

theorem packet : Data Γ (M := fun i => (e i).frame) (fun i => u i)
    (fun i => zeroJob (e i).frame) := by
  have hz := Elimination.zero_row (fun i => (e i).coordinates.tests) h.width
  refine ⟨h.prime,h.degree,h.width,h.ambient,h.basis,?_,h.actions,hz⟩
  exact Elimination.map_rows (l := fun i => (M i).gens)
    (cs := fun i => (e i).coordinates.tests) (fun _ _ => 0) h.generators (hz.liftFin _)

theorem selector :
    Word Γ (fun i => decision (e i).frame ((e i).frame.select (e i).positive)) :=
  h.packet.select Nonunit.twisted (fun i => (e i).positive)

omit h in
theorem witness_eq (i : α) (C : (e i).frame.Cut) :
    GI.FiniteAlgebra.Nonunit.witness (e i).frame.coords C.rows = some ((e i).point C).val := by
  unfold Elementary.point
  split
  · contradiction
  · assumption

theorem point (C : ∀ i, (e i).frame.Cut)
    (hr : Word Γ (fun i => Elimination.rows (e i).coordinates.tests (C i).rows)) :
    Word Γ (fun i => Elimination.row (e i).coordinates.tests ((e i).point (C i)).val) := by
  have hw := Nonunit.witness (fun i => (e i).coordinates) (fun i => (C i).rows) h.width hr
  have he : Word Γ (fun i => true :: Elimination.row (e i).coordinates.tests
      ((e i).point (C i)).val) := by
    apply hw.congr
    intro i
    change Elimination.result _ (GI.FiniteAlgebra.Nonunit.witness (e i).frame.coords (C i).rows) = _
    rw [witness_eq (e := e)]
    rfl
  exact he.drop (Num.const _ 1)

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

