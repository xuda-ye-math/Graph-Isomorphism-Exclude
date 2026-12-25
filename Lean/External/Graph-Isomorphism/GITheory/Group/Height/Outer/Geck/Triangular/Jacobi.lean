module

public import GITheory.Group.Height.Outer.Geck.Triangular.Nested

@[expose] public section

/-!
# Jacobi reductions for triangular generation

A bracket with the opposite simple generator carries either one-sided
Lie span into that same span plus the Cartan space. Jacobi reduces this
to the elementary mixed brackets because the Cartan action preserves
the one-sided span.
-/

namespace GI.Geck.Bruhat

open LieSubalgebra
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem bracket_span {s : Set L} {V : Submodule R L} {x : L}
    (hg : ∀ y ∈ s, ⁅x,y⁆ ∈ V) {y : L} (hy : y ∈ Submodule.span R s) : ⁅x,y⁆ ∈ V := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact hg y hy
  | zero => rw [lie_zero]; exact V.zero_mem
  | add y z _ _ hy hz => rw [lie_add]; exact V.add_mem hy hz
  | smul a y _ hy => rw [lie_smul]; exact V.smul_mem a hy

theorem bracket_generated {X : I → L} {V : Submodule R L} {x : L}
    (hg : ∀ i, ⁅x,X i⁆ ∈ V)
    (hs : ∀ y ∈ lieSpan R L (Set.range X), ∀ z ∈ V, ⁅y,z⁆ ∈ V)
    {y : L} (hy : y ∈ lieSpan R L (Set.range X)) : ⁅x,y⁆ ∈ V := by
  induction hy using lieSpan_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hg i
  | zero => rw [lie_zero]; exact V.zero_mem
  | add y z _ _ hy hz => rw [lie_add]; exact V.add_mem hy hz
  | smul a y _ hy => rw [lie_smul]; exact V.smul_mem a hy
  | lie y z hy hz py pz =>
    rw [leibniz_lie,← lie_skew ⁅x,y⁆ z]
    exact V.add_mem (V.neg_mem (hs z hz _ py)) (hs y hy _ pz)

theorem bracket_preserves {X : I → L} {x : L}
    (hg : ∀ i, ⁅x,X i⁆ ∈ lieSpan R L (Set.range X))
    {y : L} (hy : y ∈ lieSpan R L (Set.range X)) :
    ⁅x,y⁆ ∈ lieSpan R L (Set.range X) :=
  bracket_generated (V := (lieSpan R L (Set.range X)).toSubmodule)
    hg (fun _ ha _ hb => LieSubalgebra.lie_mem _ ha hb) hy

theorem mixed_bracket {D X : I → L} {x : L}
    (hd : ∀ i j, ⁅D i,X j⁆ ∈ lieSpan R L (Set.range X))
    (hm : ∀ i, ⁅x,X i⁆ ∈ Submodule.span R (Set.range D))
    {y : L} (hy : y ∈ lieSpan R L (Set.range X)) :
    ⁅x,y⁆ ∈ Submodule.span R (Set.range D) ⊔ (lieSpan R L (Set.range X)).toSubmodule := by
  refine bracket_generated (fun i => Submodule.mem_sup_left (hm i)) ?_ hy
  intro z hz t ht
  obtain ⟨d,hd',u,hu,rfl⟩ := Submodule.mem_sup.mp ht
  rw [lie_add]
  apply Submodule.mem_sup_right
  refine Submodule.add_mem _ (bracket_span ?_ hd') (LieSubalgebra.lie_mem _ hz hu)
  rintro _ ⟨i,rfl⟩
  rw [← lie_skew]
  exact Submodule.neg_mem _ (bracket_preserves (hd i) hz)

end GI.Geck.Bruhat
