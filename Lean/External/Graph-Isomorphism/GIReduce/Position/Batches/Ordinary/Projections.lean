module

public import GIReduce.Algebra.Finite.FixedRows
public import GITheory.Position.Batches.Ordinary.Diagonal
public import GIReduce.Position.Batches.Mixed

@[expose] public section

/-!
# Turning an ordered list of row spans into one mixed-vector problem

Use the input bases directly to compute projections. The tuple of
projections for an empty list lives in a zero-dimensional algebra. The
same criterion also handles empty spans and unequal ranks.
-/

noncomputable section

namespace GI.Position.Batches.Ordinary

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite

variable {F H V : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [DecidableEq F] (ρ : ProjectiveRight F H V) {n r : ℕ} (b : Basis (Fin n) F V)

def projection (rs : List V) : End F V :=
  LinearMap.id - reduceRows rs (Coordinates.fromBasis b).tests

theorem projection_mem (rs : List V) (v : V) : projection b rs v ∈ rowSpan F rs :=
  sub_reduceRows _ _ _

theorem projection_fixed (rs : List V) {v : V} (h : v ∈ rowSpan F rs) :
    projection b rs v = v := by
  rw [projection,LinearMap.sub_apply,LinearMap.id_apply,
    (reduceRows_iff _ _ _).mpr h,sub_zero]

def pack (xs : Fin r → List V) : Bundle F V r := fun i => projection b (xs i)

def ordinarySet (xs ys : Fin r → List V) : Set H :=
  {g | ∀ i, ρ.subspaces.act (rowSpan F (xs i)) g = rowSpan F (ys i)}

variable (xs ys : Fin r → List V) (g : H)

theorem post_right :
    (∃ a, post ρ r g (pack b xs) * a = pack b ys) ↔
      ∀ i, rowSpan F (ys i) ≤ ρ.subspaces.act (rowSpan F (xs i)) g := by
  simp only [← normalize_subspaces ρ g]
  constructor
  · rintro ⟨a,ha⟩ i y hy
    refine Submodule.mem_map.mpr ⟨_,projection_mem b (xs i) (a i y),?_⟩
    exact (congrArg (fun z : Bundle F V r => z i y) ha).trans (projection_fixed b (ys i) hy)
  · intro h
    refine ⟨fun i => (lift ρ g).symm.toLinearMap * pack b ys i,?_⟩
    funext i
    apply LinearMap.ext
    intro v
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp (h i (projection_mem b (ys i) v))
    change lift ρ g w = projection b (ys i) v at he
    change lift ρ g (projection b (xs i) ((lift ρ g).symm (projection b (ys i) v))) =
      projection b (ys i) v
    rw [← he,LinearEquiv.symm_apply_apply,projection_fixed b _ hw]

theorem post_left :
    (∃ a, pack b ys * a = post ρ r g (pack b xs)) ↔
      ∀ i, ρ.subspaces.act (rowSpan F (xs i)) g ≤ rowSpan F (ys i) := by
  simp only [← normalize_subspaces ρ g]
  constructor
  · rintro ⟨a,ha⟩ i z hz
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
    have he := congrArg (fun z : Bundle F V r => z i v) ha
    change projection b (ys i) (a i v) = lift ρ g (projection b (xs i) v) at he
    rw [projection_fixed b _ hv] at he
    exact he ▸ projection_mem b (ys i) (a i v)
  · intro h
    refine ⟨post ρ r g (pack b xs),?_⟩
    funext i
    apply LinearMap.ext
    intro v
    exact projection_fixed b _ (h i (Submodule.mem_map.mpr
      ⟨_,projection_mem b (xs i) v,rfl⟩))

theorem ordinary_iff :
    g ∈ mixedSet (diagonal ρ r) (Bundle F V r) (pack b xs) (pack b ys) ↔
      g ∈ ordinarySet ρ xs ys := by
  let := Module.Finite.of_basis (bundleBasis r b)
  change (∃ u : (Bundle F V r)ˣ, op u.val • post ρ r g (pack b xs) = pack b ys) ↔ ∀ i, _
  rw [right_ideal_iff (F := F),post_right,post_left]
  exact ⟨fun h i => le_antisymm (h.2 i) (h.1 i),fun h => ⟨fun i => (h i).ge,fun i => (h i).le⟩⟩

end GI.Position.Batches.Ordinary
