module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelected

@[expose] public section

/-!
# Preserve the small-section threshold when changing the matrix factors
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
open GI.Vector.Source

variable {b p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}
    (v : Instance p Y z)

theorem Instance.smallGroup (h : ∀ i, Small b (v.P.T i))
    (hs : Small b (perm v.q.incl).toPerm.range) : Small b v.q.H := by
  let π := (perm v.q.incl).toPerm
  let f := (MonoidHom.fst _ _).comp v.q.incl
  have hi : Injective (f.comp π.rangeRestrict.ker.subtype) := by
    intro x y he
    have hb (g : π.rangeRestrict.ker) : (v.q.incl g.val).2 = 1 := by
      have ht : π g.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp g.property)
      exact (DFunLike.congr_fun (RightAction.toPerm_ofPerm
        ((MonoidHom.snd _ _).comp v.q.incl)) g.val).symm.trans ht
    exact Subtype.ext (v.q.injective (Prod.ext he ((hb x).trans (hb y).symm)))
  refine Small.extension π.rangeRestrict ?_ hs
  intro T _ _ _ hT
  exact Small.pi h T (hT.along_injective _ hi)

variable {z' : Limits} (P : Panel z') {k : ℕ} (A : Projection v P k)

theorem Projection.axisSmall (h : Small b v.q.H) (i : P.I) :
    Nat.card (A.T i) ≤ 2^b := by
  apply h
  refine ⟨A.group,(Pi.evalMonoidHom A.T i).comp A.map,?_⟩
  classical
  intro g
  obtain ⟨u,hu⟩ := A.onto (Pi.mulSingle i g)
  exact ⟨u,by change A.map u i = g; rw [hu,Pi.mulSingle_eq_same]⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

