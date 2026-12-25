module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterJobs

@[expose] public section

/-! # Recognize the heavy-name subgroup inside any ambient subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

def fixes (a : PointBoard) (g : Perm a.points.length) : Prop :=
  ∀ j : Fin a.points.length, a.isHeavy (a.positionOf j) →
    (a.positionOf (g⁻¹ j)).val = (a.positionOf j).val

theorem fixes_iff (a : PointBoard) (S : Subgroup a.D.lifted.ambient) (g : S) :
    fixes a (a.fullAction g.val) ↔ g ∈ naming a.D S.subtype := by
  rw [← nameTest_iff a.D S.subtype g,nameTest,decide_eq_true_eq]
  have moved (j : Fin a.points.length) :
      a.positions.get (a.positionOf ((a.fullAction g.val)⁻¹ j)) =
        g.val.val.outer⁻¹ (a.positions.get (a.positionOf j)) :=
    congrArg (fun v : a.D.lifted.Point => v.val.1) (a.full_inverse g.val j).symm
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := a.fronts i.val
    have ht : a.isHeavy (a.positionOf j) := by
      unfold isHeavy
      rw [hj]
      exact i.property
    have e := moved j
    rw [Fin.ext (h j ht),hj] at e
    exact (Equiv.Perm.inv_eq_iff_eq.mp e.symm).symm
  · intro h j hj
    apply congrArg Fin.val
    apply a.D.positionOrder.distinct.get_inj_iff.mp
    rw [moved]
    exact Equiv.Perm.inv_eq_iff_eq.mpr (h ⟨_,hj⟩).symm

theorem readFixes (h : Names Γ x) (g : ∀ i, Perm (x i).points.length)
    (hg : Scan.Table Γ g) :
    Num Γ (fun i => bit (fixes (x i) (g i))) := by
  let n := fun i => (x i).points.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := h.toLengths.pull inc
  have src := (t.locate Sigma.snd (Num.finIndex Γ n)).site
  have dst := (t.locate (fun z => (g z.1)⁻¹ z.2)
    (((hg.inv h.total).liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n))).site
  have tag := h.heavy inc (fun z => (x z.1).positionOf z.2) src
  unfold fixes
  apply bit_forall h.total
  apply (bit_not (bit_and tag (bit_not (bit_eq_num dst src)))).congr
  intro z
  exact congrArg bit (propext (by simp only [not_and,not_not,positionOf]))


theorem nameMatches (h : Names Γ x) (S : ∀ i, Subgroup (x i).D.lifted.ambient) :
    Seed.Matches Γ (fun i => cosets (naming (x i).D (S i).subtype))
      (fun _ => QuotientGroup.mk 1) (fun i => (x i).fullAction.comp (S i).subtype) := by
  apply PrefixRead.RowScan.matchesOfTest _ h.total
  intro β Δ e inc g hg
  exact (readFixes (h.pull inc) _ hg).congr fun i =>
    congrArg bit (propext (fixes_iff (x (e i)) (S (e i)) (g i)))

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
