module

public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Bridge
public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Leaves
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Realizing a matched family from dimension colors

A full comparison of source and target ranks gives the two equalities
required to compare projectors at each movement and at the identity.
All coordinates of an ideal are chosen by reduction in its parent basis.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open GI.Auxiliary.SingleExponential.Operators

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

open Module GI.Position.Batches

variable {σ : RightAction G Z} {c : Z → I} {d : Hand}
    (P : Pattern F ρ C σ c d)

namespace Pattern

def colors : Set G :=
  {g | ∀ z, finrank F (P.Y (σ.act z g)) = finrank F (P.X z)}

theorem target (h : P.colors = Set.univ) (z : Z) :
    finrank F (P.Y z) = finrank F (P.X z) := by
  have e : 1 ∈ P.colors := h.symm ▸ Set.mem_univ _
  exact (congrArg (fun w => finrank F (P.Y w)) (σ.act_one z)).symm.trans (e z)

theorem source (h : P.colors = Set.univ) (z : Z) (g : G) :
    finrank F (P.X (σ.act z g)) = finrank F (P.X z) := by
  have e : g ∈ P.colors := h.symm ▸ Set.mem_univ _
  exact (P.target h _).symm.trans (e z)

variable [∀ i, IsSimpleRing (C i)] [∀ i, IsSemisimpleRing (C i)] [∀ i, Finite (C i)]
    [DecidableEq F] (M : Motion F ρ C) (b : ∀ i, IndexedBasis F (C i))

def build (h : P.colors = Set.univ) : Matches M P where
  u z g := transport (b _).2 d (M.pull (P.step z g)) _ _ (P.first z) (P.first _)
    (standardBasis (b _).2 _).2 (standardBasis (b _).2 _).2 (P.source h z g)
  v z := transport (b _).2 d (M.pull (ρ.act_one (c z))) _ _ (P.first z) (P.second z)
    (standardBasis (b _).2 _).2 (standardBasis (b _).2 _).2 (P.target h z)
  source _ _ := transport_maps _ _ _ _ _ _ _ _ _ _
  target _ := transport_maps _ _ _ _ _ _ _ _ _ _

end Pattern

end GI.Auxiliary.SingleExponential.Components.Ideals
