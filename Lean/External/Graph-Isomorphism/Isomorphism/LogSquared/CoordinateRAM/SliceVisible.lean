module

public import Isomorphism.LogSquared.CoordinateRAM.SliceRows

@[expose] public section

/-! # A corner is a nonunital subring with the given projection as its identity -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    (s : ∀ i, Slice (E i) (V i))
    (hs : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (s i).proj))

include h hs

theorem cornerSize :
    Num Γ (fun i => ((s i).coords (Coordinates.fromBasis (b i))).dimension) :=
  (count (basisRows h s hs)).congr fun i => by
    simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]

theorem visible : Nonunit.Visible Γ
    (fun i => ((s i).coords (Coordinates.fromBasis (b i))).elimBasis) := by
  let T := fun i => (s i).lift.restrictScalars (ZMod (p i))
  let d := fun i => Coordinates.fromBasis (b i)
  let c := fun i => ((s i).coords (d i)).elimBasis
  have he := cornerSize h s hs
  have ht := basisRows h s hs
  refine ⟨h.prime,he,?_,?_⟩
  · exact Nonunit.pull T d c h.prime h.width he ht (fun i => (s i).lift_inj)
      (fun _ => 1) hs
  intro β Δ f inc x y hx hy
  let T' := fun z => T (f z)
  let d' := fun z => d (f z)
  let c' := fun z => c (f z)
  have h' := h.weaken inc
  have ev := Nonunit.push T' d' c' h'.prime h'.width (he.weaken inc) (ht.weaken inc)
  have hxy := h'.mul (fun z => T' z (x z)) (fun z => T' z (y z)) (ev x hx) (ev y hy)
  exact Nonunit.pull T' d' c' h'.prime h'.width (he.weaken inc) (ht.weaken inc)
    (fun z => (s (f z)).lift_inj) (fun z => x z * y z)
    (hxy.congr fun z => congrArg (row (d' z).tests) ((s (f z)).lift_mul _ _).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
