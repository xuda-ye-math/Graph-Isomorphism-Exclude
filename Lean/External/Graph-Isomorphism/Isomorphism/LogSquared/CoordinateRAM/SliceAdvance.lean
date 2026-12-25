module

public import Isomorphism.LogSquared.CoordinateRAM.SliceVisible

@[expose] public section

/-! # One observable nonunit step, returning only the ambient projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]


section
variable {q : ℕ} [Fact q.Prime] {K X : Type} [Field K] [Algebra (ZMod q) K]
  [AddCommGroup X] [Module K X] [Module (ZMod q) X] [IsScalarTower (ZMod q) K X]
  [FiniteDimensional K X] (d : Coordinates (ZMod q) (End K X)) (z : Slice K X)

theorem miss (he : Nonunit.out (z.detect d) = none) :
    z.proj = (Slice.next d z).proj := by
  unfold Slice.next
  cases hv : z.detect d with
  | field _ => rfl
  | found _ _ _ => rw [hv] at he; contradiction

theorem hit (x : End K z.U) (he : Nonunit.out (z.detect d) = some x) :
    z.lift x * Cut.inner d (z.lift x) = (Slice.next d z).proj := by
  unfold Slice.next
  cases hv : z.detect d with
  | field hf => rw [hv] at he; contradiction
  | found a _ _ =>
    rw [hv] at he
    have h : a = x := Option.some.inj he
    subst x
    rfl

end
variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    (s : ∀ i, Slice (E i) (V i))
    (hs : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (s i).proj))

variable [∀ i, FiniteDimensional (E i) (V i)]

include h hs
theorem advance :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      (Slice.next (Coordinates.fromBasis (b i)) (s i)).proj) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let c := fun i => ((s i).coords (d i)).elimBasis
  have hz := (visible h s hs).run Nonunit.twisted
  apply Nonunit.by_result (p := p) (V := fun i => End (E i) (s i).U)
    (cs := fun i => (Coordinates.fromBasis (c i)).tests)
    (fun i => Nonunit.out ((s i).detect (d i))) hz
  · intro β e he
    exact (hs.reindex e).congr fun j => congrArg (row (d (e j)).tests)
      (miss _ _ (he j))
  intro β e x he hx
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have h' := h.reindex e
  let X := fun j => (s (e j)).lift (x j)
  have hw := Nonunit.push (fun j => (s (e j)).lift.restrictScalars (ZMod (p (e j))))
    (fun j => d (e j)) (fun j => c (e j)) h'.prime h'.width
    ((cornerSize h s hs).weaken inc) ((basisRows h s hs).weaken inc) x hx
  exact (h'.mul X _ hw (inner h' X hw)).congr fun j => congrArg (row (d (e j)).tests)
    (hit _ _ _ (he j))

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
