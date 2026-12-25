module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCompleteChange

@[expose] public section

/-!
# Decompose the radical-free quotient to instantiate the surviving factors
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (v : Instance p Y z)
attribute [local instance] Instance.eqGroup jointDefect_normal

attribute [local instance] Instance.finite_source Instance.fields
variable (main : CFSG) (c : CoverFacts) (facts : PolarFacts)
    {ℓ : ℕ} (S : PanelState p ℓ v.P)
    [Group.IsSolvable (perm v.q.incl).toPerm.range]
    (gap : Gap (named v.P.L v.q.incl) ⊤ z.t) (U : Bases v)

def allElements (T : Type) [Finite T] : CoverTable T := by
  letI := Fintype.ofFinite T
  exact ⟨Finset.univ.toList,fun x => by simp,Finset.nodup_toList _⟩

def fromQuotient {Q : Type} [Group Q] [Finite Q] (q : v.q.H →* Q) (hq : Surjective q)
    [Group.IsSolvable q.ker] (hr : RadicalFree Q) : Change v S.radius ℓ := by
  classical
  let P := Classical.choice hr.powers
  letI : Fintype (minima Q) := Fintype.ofFinite _
  let tables := fun i => allElements (simpleType P i)
  letI : Fintype (Survivors P tables 512 z.r) := Fintype.ofFinite _
  exact completeChange v q hq hr P tables main c gap facts S U

def fromSeries (t : ChiefSeries v.q.H ⊤) : Change v S.radius ℓ := by
  let q := QuotientGroup.mk' t.intersection
  letI : Group.IsSolvable q.ker := by
    rw [show q.ker = t.intersection from QuotientGroup.ker_mk' _]
    infer_instance
  exact fromQuotient v main c facts S gap U q (QuotientGroup.mk'_surjective _)
    (RadicalFree.quotient _ (fun K _ _ => t.le_intersection K))

def panelChange : Change v S.radius ℓ :=
  fromSeries v main c facts S gap U (Classical.choice (ChiefSeries.exists_for ⊤))

end Passive

end Mixed
end GI.LogSquared.Positions
end

