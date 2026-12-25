module

public import GIReduce.LogSquared.Positions.TreePassiveFrame
public import GIReduce.Algebra.Finite.Subspace.Effective

@[expose] public section

/-!
# A cyclic leaf in a solvable permutation envelope as one linear question
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y]
    {E : Envelope Y} {d : ℕ} {α : Type} (q : Cyclic (ZMod p) E.image d α)
    {e n m : ℕ} (f : Basis (Fin e) (ZMod p) q.F)
    (b : Basis (Fin n) q.F q.V) (a : Basis (Fin m) q.F q.C)

def Cyclic.letters : Domain q.H Y where
  ρ := RightAction.ofPerm (E.image.subtype.comp q.incl)
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact E.image.subtype_injective.comp q.injective
  points := Finset.univ.toList
  covers := by simp
  nodup := Finset.nodup_toList _

variable [Group.IsSolvable E.image]

def Cyclic.linearLeaf : LinearQuestion q.F q.H (End q.F q.V) Y where
  solvable := Group.isSolvable_of_isSolvable_injective q.injective
  generators := q.seeds.entries
  generated := q.seeds.top
  faithful := q.letters.ρ
  injective := q.letters.faithful
  points := q.letters.points
  complete := q.letters.covers
  dimension := n*n
  basis := b.end.reindex finProdFinEquiv
  action := q.task.action.conjugation
  source := ProjectiveRight.endRows b (cyclicRows a q.x)
  target := ProjectiveRight.endRows b (cyclicRows a q.y)

theorem Cyclic.linearLeaf_exact :
    (q.linearLeaf b a).solutions = mixedSet q.task.action q.C q.x q.y := by
  rw [mixedSet_eq q.task.action a q.task.commutes]
  exact Set.ext fun g => q.task.action.endRows_iff b _ _ g

end Passive

end Mixed
end GI.LogSquared.Positions
end

