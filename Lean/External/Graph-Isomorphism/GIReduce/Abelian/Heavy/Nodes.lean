module

public import GIReduce.Vector.Affine.Search.Section
public import GITheory.Abelian.Heavy.Lift

@[expose] public section

/-!
# Short generators for cover operations

A node represents a normal subgroup by at most the square of the
permutation degree many generators. Restriction only attaches proofs
to the supplied generators. All subgroup comparisons use sifting.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Service GI.Vector.Affine.Search Subgroup Function

variable {G X : Type} [Group G] {n : ℕ} (A B U W : Node G n)

def full := fullList W.group W.gens W.generated

theorem generated : listGroup (full W) = ⊤ := fullList_eq _ _ _

theorem full_length : (full W).length ≤ n^2 := by
  rw [full,fullList,liftList_length]
  exact W.short

def inside (h : A.group ≤ W.group) : Node W.group n where
  group := A.group.subgroupOf W.group
  normal := inferInstance
  gens := liftList W.group A.gens (A.generated.le.trans h)
  generated := by rw [liftList_eq,A.generated]
  short := by rw [liftList_length]; exact A.short

theorem layer (u : B.Head) : Layer B.group u.upper.group := ⟨u.strict,u.kind⟩

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (A B U W : Node G (Fintype.card X)) (s : List G) (hs : listGroup s = ⊤)

include D in
omit [DecidableEq G] [DecidableEq X] in
theorem power_bound : Nat.card G ≤ 2 ^ (Fintype.card X ^ 2) := by
  rw [pow_two,← Nat.card_eq_fintype_card]
  exact card_le_degree_pow D.ρ D.faithful

def bracket : Node G (Fintype.card X) where
  group := ⁅B.group,W.group⁆
  normal := inferInstance
  gens := D.normal s (NormalList.commutators B.gens W.gens)
  generated := by
    have : (listGroup B.gens).Normal := B.generated.symm ▸ B.normal
    have : (listGroup W.gens).Normal := W.generated.symm ▸ W.normal
    rw [D.normal_eq hs,NormalList.commutators_generate,B.generated,W.generated]
  short := D.normal_bound _ _

def test : Bool :=
  let J := W.join D B
  let C := bracket D B W s hs
  let Y := (W.derived D s hs).join D A
  J.includes D U.gens && U.includes D J.gens && A.includes D C.gens && Y.includes D W.gens

theorem test_iff : test D A B U W s hs ↔ Pass A.group B.group U.group W.group := by
  simp only [test,Bool.and_eq_true,Node.includes_iff,Node.generated]
  exact ⟨fun ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ => ⟨le_antisymm h₂ h₁,h₃,h₄⟩,
    fun h => ⟨⟨⟨h.spans.ge,h.spans.le⟩,h.central⟩,h.perfect⟩⟩

end GI.Abelian.Heavy.Compute
