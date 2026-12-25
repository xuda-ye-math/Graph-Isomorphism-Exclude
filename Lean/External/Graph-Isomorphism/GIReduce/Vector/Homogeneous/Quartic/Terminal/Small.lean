module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.EnumerationCost
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Existence

@[expose] public section

/-!
# Small-index terminal answers

The executable test uses two orders of permutation groups. The
resulting index is exactly the desired quotient index. The subgroup
may be a preimage of a cyclic group, or the full kernel when only
that kernel is known to be solvable.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.FiniteAlgebra GI.Tables

variable {p d u w v e : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w v}
    {C : Split.Cyclic A.top.ker d u} {t : Raised.Plan} {j : Internal d}
    {R : Frame j} {r : Rates}

theorem restrict_solvable (A : Relative N u w v) (l : List N.G) (D : Subgroup A.G)
    (hl : listGroup l ≤ D.comap A.denote) (hs : Group.IsSolvable D) :
    Group.IsSolvable (N.restrict l).action.left.range := by
  let f := (A.denote.subgroupComap D).comp (Subgroup.inclusion hl)
  apply solvable_range_via f (MonoidHom.id _) _ (by infer_instance)
  intro x hx
  have hg : A.denote x.val = 1 := congrArg Subtype.val hx
  have hk : x.val ∈ N.action.left.ker :=
    (A.joint_kernel.le.trans inf_le_right : A.denote.ker ≤ N.action.left.ker) hg
  exact hk

theorem root_solvable (A : Relative N u w v) (hs : Group.IsSolvable A.top.ker) :
    Group.IsSolvable (N.restrict A.roots).action.left.range :=
  A.restrict_solvable _ A.top.ker A.relative_kernel.le hs

theorem LiftList.solvable_restriction (S : LiftList A C) :
    Group.IsSolvable (N.restrict S.gens).action.left.range := by
  have := A.cyclic C
  exact A.restrict_solvable _ (A.cyclicGroup C) S.generated.le
    (Group.isSolvable_of_comm (isMulCommutative_iff.mp IsCyclic.isMulCommutative))

variable [DecidableEq P]

theorem root_index (A : Relative N u w v) :
    Enumerate.index N A.roots = Nat.card A.Q := by
  have ho : (A.top.comp A.denote).range = ⊤ := MonoidHom.range_eq_top.mpr (A.projects.comp A.onto)
  rw [Enumerate.index_eq,A.relative_kernel,Subgroup.index_ker,ho,Subgroup.card_top]

theorem LiftList.index_eq (S : LiftList A C) :
    Enumerate.index N S.gens = (A.cyclicGroup C).index := by
  rw [Enumerate.index_eq,S.generated,preimage,Subgroup.index_comap_of_surjective _ A.onto]

omit [DecidableEq P] in
theorem LiftList.list_bound (S : LiftList A C) {n : ℕ} (hn : N.Bounds n) :
    S.gens.length ≤ n^12 :=
  S.short.trans ((Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul n 6 2).symm)

def Enumerate.answer (R : Frame j) (hd : 5 ≤ d)
    (h : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (budget : Mixed.Budget t e) (hn : N.Bounds (vectorSize t j))
    (l : List N.G) (hs : Group.IsSolvable (N.restrict l).action.left.range)
    (hl : l.length ≤ (vectorSize t j)^12) (hi : Enumerate.index N l ≤ (vectorSize t j)^12)
    (y : N.VectorPair) : TerminalAnswer R t N y where
  body := .charge (Enumerate.units l hs y) (.done (Enumerate.merged l hs y).answer)
  valid _ _ := Enumerate.correct l hs y
  localCost _ := by
    rw [Query.localCost,Query.localCost,Nat.add_zero]
    have h₂ := (by decide : 2 ≤ 16).trans hn.large
    exact (Enumerate.units_bound l hs y hn hl hi (vector_degree budget j)).trans
      ((Nat.le_add_left _ _).trans (RelativeRate.work hd h h₂))
  requests _ := Nat.zero_le _

def LiftList.small (S : LiftList A C) (R : Frame j) (hd : 5 ≤ d)
    (h : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (budget : Mixed.Budget t e) (hn : N.Bounds (vectorSize t j))
    (hi : Enumerate.index N S.gens ≤ (vectorSize t j)^12)
    (y : N.VectorPair) : TerminalAnswer R t N y :=
  Enumerate.answer R hd h budget hn S.gens S.solvable_restriction (S.list_bound hn) hi y

end GI.Vector.Homogeneous.Relative
