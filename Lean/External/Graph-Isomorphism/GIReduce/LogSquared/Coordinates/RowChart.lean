module

public import GIReduce.LogSquared.Coordinates.BlockChart
public import GIReduce.LogSquared.Coordinates.LinearLayout

@[expose] public section

/-!
# A single width for each orbit and exact agreement of the position sums
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

variable (D : SlotOrbit (R.blockPerm c main O))

abbrev Rows := R.Blocks c main O ⊕ (Σ b, Atoms.LetterType R.labels b)

abbrev Types := D.Rep ⊕ Atoms.Key R.labels

def widthByType : R.Types c main O D → ℕ :=
  Sum.elim (fun j => R.weight c main O (.inl (D.embed j))) (fun _ => 1)

def rowEquiv : R.Rows c main O ≃ R.Positions c main O :=
  Equiv.sumCongr (Equiv.refl _) (sigmaAssoc
    (fun j (k : Atoms.Large (R.labels j)) => Atoms.Atom (R.labels j) k.val))

variable [Fintype (Whole C c main O)]

abbrev layout := (R.mixedTable c main O D).layout

theorem identical (x : R.Rows c main O) :
    R.widthByType c main O D ((R.layout c main O D).color x) =
      R.weight c main O (R.rowEquiv c main O x) := by
  cases x with
  | inr => rfl
  | inl x =>
    change R.weight c main O (.inl (D.embed (D.kind x))) = R.weight c main O (.inl x)
    rw [← D.kind_target,R.width_perm]

theorem mass_eq :
    LinearLayout.mass (R.layout c main O D) (R.widthByType c main O D) =
      ∑ x, R.weight c main O x :=
  Fintype.sum_equiv (R.rowEquiv c main O) _ _ (R.identical c main O D)

theorem charts (i : R.Types c main O D) :
    LinearChart.At ((R.layout c main O D).locals i) (R.widthByType c main O D i)
      (Cutoff.threshold N.action.weight) p := by
  cases i with
  | inl j =>
    exact LinearChart.transport (OrbitTable.equivalence D (R.Local c main O) j)
      (R.blockChart c main O (D.embed j))
  | inr b =>
    let _ := Classical.typeDecidableEq ↥((R.layout c main O D).locals (.inr b))
    apply LinearChart.small _ rfl (one_light _)
    change Subsingleton ↥(⊥ : Subgroup (OrbitTable.Base D (R.Local c main O)))
    infer_instance

theorem linear :
    LinearLayout (R.layout c main O D) (R.widthByType c main O D)
      (Cutoff.slots N.action.weight) (Cutoff.width d N.action.weight) p where
  slots := (Fintype.card_congr (R.rowEquiv c main O)).le.trans (R.capacity c main O)
  lower := (by decide : 5 ≤ 64).trans (le_max_left _ _)
  width := (Cutoff.threshold_lower _).trans (le_max_left _ _)
  cutoff := le_max_left _ _
  charts := R.charts c main O D
  bounded x := (R.identical c main O D x).le.trans (R.individual c main O _)
  letters i hi := by cases i <;> first | rfl | contradiction

end Row

end Native
end

end GI.LogSquared.Coordinates

