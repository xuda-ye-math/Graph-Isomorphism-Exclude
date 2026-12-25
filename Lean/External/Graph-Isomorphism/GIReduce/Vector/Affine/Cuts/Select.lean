module

public import GIReduce.Vector.Affine.Cuts.Basis
public import GIReduce.Vector.Affine.Descent.Loop
public import GIReduce.Algebra.Finite.Nonunit.Run
public import GIReduce.Algebra.Finite.Radical
public import GITheory.Algebra.Finite.Nonunit.Commutant

@[expose] public section

/-!
# Finding a cut or certifying a simple affine input

Only the ordinary linear action is used at this stage. Its cover and
image may both be nonsolvable. All bases are computed from supplied
coordinates and generators.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

def opData := N.action.opCoordinates N.gens N.coords N.generated

def opBasis := N.opData.elimBasis

theorem algebraSize : N.opData.dimension ≤ N.width ^ 2 := by
  have h := (N.action.opCoordinates_length N.gens N.coords N.generated).2
  refine N.opData.dimension_le_probes.trans (h.le.trans ?_)
  rw [sq]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

theorem algebraArtinian : IsArtinianRing N.action.operators :=
  IsArtinianRing.of_finite (ZMod p) _

def fromRadical (x : N.action.operators) (hn : x ≠ 0)
    (hx : x ∈ Ring.jacobson N.action.operators) : N.Cut := by
  let v := N.coords.imageVector x.val (fun he => hn (Subtype.ext he))
  let rs := N.opData.gens.map (N.action.evaluate v.val)
  have he : rowSpan (ZMod p) rs = (N.action.evaluate v.val).range := by
    rw [show rs = _ from rfl,Coordinates.rowSpan_image,N.opData.spans,Submodule.map_top]
  refine cut rs (by rw [he]; exact N.action.cyclic_stable _)
    (by rw [he]; exact N.action.cyclic_nonzero v.property.1) ?_
  rw [he]
  have := N.algebraArtinian
  obtain ⟨w,hw⟩ := v.property.2
  rw [← hw]
  exact N.action.cyclic_radical hx (hw.symm ▸ v.property.1)

def fromCommutant (x : N.action.commutant N.opBasis) (hn : x ≠ 0) (hu : ¬IsUnit x) :
    N.Cut := by
  have : Finite (N.action.commutant N.opBasis) := Module.finite_of_finite (ZMod p)
  refine cut (N.coords.nullRows x.val) ?_ ?_ ?_
  · rw [N.coords.nullRows_exact]
    exact N.action.kernel_stable N.opBasis x
  · rw [N.coords.nullRows_exact]
    exact LinearRight.nonunit_kernel hu
  · rw [N.coords.nullRows_exact]
    exact LinearRight.nonzero_kernel hn

def commutantBasis :=
  centralBasis N.coords.endomorphisms.elimBasis (fun i => (N.opBasis i).val)

theorem commutantSize : N.coords.endomorphisms.dimension ≤ N.width ^ 2 := by
  refine N.coords.endomorphisms.dimension_le_probes.trans (N.coords.end_lengths.2.le.trans ?_)
  rw [sq]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

def fromSemisimple (hn : 0 < N.dimension) (hr : Ring.jacobson N.action.operators = ⊥) :
    Decision N := by
  have := N.dimension_pos_iff.mp hn
  have := N.algebraArtinian
  match Nonunit.run N.commutantBasis with
  | .field h => exact .inr ⟨N.action.simple_of_commutant N.opBasis hr h⟩
  | .found x hx hu => exact .inl (N.fromCommutant x hx hu)

def select (hn : 0 < N.dimension) : Decision N := by
  match he : Nonunit.witness N.opData (Radical.radicalRows N.opBasis) with
  | some x =>
    obtain ⟨hx,hz⟩ := Nonunit.witness_some N.opData he
    have hm := row_mem (K := ZMod p) hx
    rw [Radical.radicalRows_span] at hm
    exact .inl (N.fromRadical x hz hm)
  | none =>
    have hm := Nonunit.witness_none N.opData he
    rw [Radical.radicalRows_span] at hm
    apply N.fromSemisimple hn
    apply bot_unique
    intro x hx
    have h : x ∈ (Ring.jacobson N.action.operators).restrictScalars (ZMod p) := hx
    rw [hm,Submodule.mem_bot] at h
    exact h

end GI.Vector.Affine.Frame
