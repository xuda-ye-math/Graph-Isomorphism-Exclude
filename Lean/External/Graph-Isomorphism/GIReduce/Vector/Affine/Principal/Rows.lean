module

public import GITheory.Vector.Affine.Principal.Scalar
public import GIReduce.Vector.Affine.Cuts.Select

@[expose] public section

/-!
# Coordinate lists for the annihilator and its line

Evaluate the image algebra generators at the input vector and
use the supplied probes to compute the annihilator. Evaluation of
the computed commutant basis supplies the residual line coordinates.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

theorem endomorphism_field (hs : N.action.Simple) (hn : Nontrivial N.V) :
    IsField (N.action.commutant N.opBasis) := by
  cases Nonunit.run N.commutantBasis with
  | field h => exact h
  | found x hx hu =>
    let c := N.fromCommutant x hx hu
    exact ((hs _ (fun g => (c.stable g).le)).elim c.nonzero c.proper).elim

def annRows (v : N.V) :=
  kernelRows N.opData.gens (N.coords.tests.map fun (t : N.V →ₗ[ZMod p] ZMod p) => ⇑(t.comp (N.action.evaluate v)))

theorem annRows_spec (v : N.V) :
    rowSpan (ZMod p) (N.annRows v) = N.action.annihilator v := by
  have h (f : N.action.operators → ZMod p)
      (hf : f ∈ N.coords.tests.map fun (t : N.V →ₗ[ZMod p] ZMod p) => ⇑(t.comp (N.action.evaluate v))) :
      LinearOnSpace ⊤ f := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  ext T
  rw [annRows,kernelRows_correct h le_top,N.opData.spans,and_iff_right Submodule.mem_top]
  constructor
  · intro he
    exact N.coords.separates (N.action.evaluate v T)
      (fun t ht => he _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  · intro he t ht
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact (congrArg c ((N.action.mem_annihilator _ _).mp he)).trans (map_zero c)

theorem annRows_length (v : N.V) : (N.annRows v).length ≤ N.width ^ 2 + 1 := by
  rw [annRows,kernelRows_length]
  refine (N.action.opCoordinates_length N.gens N.coords N.generated).1.trans
    (Nat.add_le_add_right ?_ _)
  rw [sq]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

def comData : Coordinates (ZMod p) (N.action.commutant N.opBasis) :=
  Coordinates.fromBasis N.commutantBasis

def lineRows (v : N.V) :=
  N.comData.gens.map
    (Solvable.evaluate (N.action.commutant N.opBasis) v)

theorem lineRows_spec (v : N.V) :
    rowSpan (ZMod p) (N.lineRows v) = N.action.line N.opBasis v := by
  rw [lineRows,Coordinates.rowSpan_image,N.comData.spans,
    Submodule.map_top]
  rfl

theorem lineRows_length (v : N.V) : (N.lineRows v).length ≤ N.width ^ 2 := by
  rw [lineRows,List.length_map]
  simp only [comData,Coordinates.fromBasis,List.length_map,List.length_finRange]
  exact (centralRows_correct _ _).1.trans N.commutantSize

def lineData (v : N.V) : Coordinates (ZMod p) (N.action.line N.opBasis v) where
  gens := Coordinates.innerRows (N.lineRows v) _ (N.lineRows_spec v).le
  tests := N.coords.tests.map fun t => t.comp (N.action.line N.opBasis v).subtype
  spans := by
    apply Submodule.map_injective_of_injective (N.action.line N.opBasis v).subtype_injective
    rw [Coordinates.innerRows_span,Submodule.map_subtype_top,N.lineRows_spec]
  separates z h := Subtype.ext (N.coords.separates z.val fun t ht =>
    h _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

end GI.Vector.Affine.Frame
