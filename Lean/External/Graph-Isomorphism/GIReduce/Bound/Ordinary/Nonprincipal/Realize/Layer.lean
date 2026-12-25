module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Batch
public import GIReduce.Algebra.Finite.Cost.Permutation.Schreier

@[expose] public section

/-!
# Initial orbit partition on the factor labels

The Boolean matrix tests the relation used to number the orbit
classes. Each test comes with a permutation program including all
orbit rounds and the image comparisons. The table reserves a fresh
test at each pair and three scans for numbering and lookup.
-/

namespace GI.FiniteAlgebra.PermutationProgram

open GI.Tables

variable {G : Type} [Group G] [DecidableEq G] {n : ℕ} (ρ : RightAction G (Fin n))
    (s : List G) [(listGroup s).Normal]

def layerTest (i j : Fin n) : Plan G (Fin n) Bool :=
  (orbit i s).bind fun l => (search (sends i j) l).bind fun b => .done b.isSome

def layerUnits (n k : ℕ) := orbitUnits n k + n*2

theorem layerTest_spec (i j : Fin n) :
    let L := Fixed.OrbitLayer.build ρ s rfl
    Computes ρ (layerTest s i j) (decide (L.layer.parent i = L.layer.parent j))
      (layerUnits n s.length) := by
  have he := orbit_spec ρ i s le_rfl
  rw [Fintype.card_fin] at he
  refine he.bind ?_
  refine (((search_spec (sends_spec ρ i j) _).thenRet Option.isSome).relax
    (Nat.mul_le_mul_right _ ((Sift.orbitReps_length _ _ _).trans_eq (Fintype.card_fin n)))).replace ?_
  apply Bool.eq_iff_iff.mpr
  rw [List.find?_isSome,decide_eq_true_eq,Fixed.OrbitLayer.same]
  simp only [decide_eq_true_eq]
  exact (List.mem_map.symm.trans (Fixed.OrbitLayer.orbit_iff ρ s rfl i j))

def layerProgram (n : ℕ) (s : List G) : Plan G (Fin n) (List (List Bool)) :=
  collect (fun i => collect (layerTest s i) (List.finRange n)) (List.finRange n)

theorem layerProgram_spec :
    let L := Fixed.OrbitLayer.build ρ s rfl
    Computes ρ (layerProgram n s)
      ((List.finRange n).map fun i =>
        (List.finRange n).map fun j => decide (L.layer.parent i = L.layer.parent j))
      (n * n * layerUnits n s.length) := by
  have he := collect_spec (fun i => collect_spec (layerTest_spec ρ s i) (List.finRange n))
    (List.finRange n)
  rw [List.length_finRange,← Nat.mul_assoc] at he
  exact he

def layerFee (n k : ℕ) := n*n*layerUnits n k + n*n*(n+n+n)

theorem layerFee_bound {b k : ℕ} (hb : 16 ≤ b) (hn : n ≤ b^6) (hk : k ≤ b^12) :
    layerFee n k ≤ b^48 := by
  have h₂ := (by decide : 2 ≤ 16).trans hb
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have h₃ := Size.one ((by decide : 3 ≤ 16).trans hb)
  have hl := Size.mul (Size.one h₂) hk
  have hr := Size.plus h₂ (Size.plus h₂ hk (Size.mul hn hl))
    (Size.mul (Size.mul hn (Size.plus h₂ h₁ hl)) (Size.mul hn h₃))
  have hu := Size.plus h₂ (Size.mul hn hr) (Size.mul hn (Size.one h₂))
  exact Size.plus h₂ (Size.mul (Size.mul hn hn) hu)
    (Size.mul (Size.mul hn hn) (Size.plus h₂ (Size.plus h₂ hn hn) hn))

end GI.FiniteAlgebra.PermutationProgram
