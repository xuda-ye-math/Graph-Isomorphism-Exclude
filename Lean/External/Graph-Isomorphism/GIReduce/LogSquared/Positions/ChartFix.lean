module

public import GIReduce.LogSquared.Positions.ChartSelect

@[expose] public section

/-!
# The scanned join fixes the exact cyclic source of the returned coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)

open GI.FiniteAlgebra.Transport MulOpposite
attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] (c : GeneratorCoset S)

abbrev branch := listGroup c.generators
abbrev inside := η.comp (branch c).subtype
omit [Fintype ι] in
include fixedNames in
theorem still (g : branch c) (i : Heavy A w u) :
    (inside D η c g).val.outer i.val = i.val := fixedNames g.val i

variable (hc : RightSet (branch c) c.rep =
    Matches (permute D η r) (grid D η R x y E z r))

omit [Fintype ι] in
include hc in
theorem whole_branch (g : branch c) :
    inside D η c g * (η c.rep * z) ∈ relaxed D R x y E r := by
  rw [matches_iff] at hc
  have h : g.val * c.rep ∈ RightSet (branch c) c.rep :=
    (mul_mem_rightSet _ _ _).mpr g.property
  rw [hc] at h
  change η (g.val * c.rep) * z ∈ relaxed D R x y E r at h
  rw [map_mul,mul_assoc] at h
  exact h

omit [Fintype ι] in
theorem scalars (g : S) (v : V) (d : C) :
    (R.action.comap η).act g (op d • v) = op d • (R.action.comap η).act g v :=
  R.commutes _ _ _

include hc in
theorem fixes [Finite F] [FiniteDimensional F V] [FiniteDimensional F C]
    (hd : D.lifted.LocalCommutes R) {m : ℕ} (a : Basis (Fin m) F C) :
    core D (inside D η c) (still D η fixedNames c) r ≤
      ((R.action.comap η).subspaces.comap (branch c).subtype).stabilizer
        (rowSpan F (cyclicRows a x)) := by
  intro g hg
  have hx : g.val ∈ mixedSet (R.action.comap η) C x x :=
    stabilized D (inside D η c) (still D η fixedNames c) R x y E hd
      (whole_branch D η R x y E z c hc) hg
  rw [mixedSet_eq _ a (scalars D η R)] at hx
  exact hx

end Chart

end Mixed
end GI.LogSquared.Positions
end

