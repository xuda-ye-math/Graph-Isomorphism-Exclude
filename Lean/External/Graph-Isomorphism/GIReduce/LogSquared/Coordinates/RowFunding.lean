module

public import GIReduce.LogSquared.Coordinates.RowChart
public import GIReduce.LogSquared.Coordinates.AtlasReturn

@[expose] public section

/-!
# Positive weights and finite local alphabets on all occupied rows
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

private theorem natural_pos {T : Type} [Group T] {q k : ℕ} (D : NaturalCover T q k) :
    0 < k := by
  rw [← D.cost]
  exact Nat.mul_pos ((by decide : 0 < 20).trans_le D.sizes.dimension)
    (Nat.clog_pos (by decide) (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card))

theorem positive (x : R.Positions c main O) : 0 < R.weight c main O x := by
  rcases x with (i|i)|k
  · exact Nat.add_pos_right _ (by decide : 0 < 2)
  · rcases (local_model C c main O i).1 with ⟨hw,_⟩|⟨_,⟨D⟩⟩
    · exact (by decide : 0 < 1).trans_eq hw.symm
    exact natural_pos D
  · exact Nat.zero_lt_one

instance localFinite (x : R.Blocks c main O) : Finite (R.Local c main O x) := by
  obtain ⟨T,_⟩ := R.blockChart c main O x
  let _ := Fintype.ofList _ T.elements.all
  exact Finite.of_surjective T.project T.onto

instance localDec (x : R.Blocks c main O) : DecidableEq (R.Local c main O x) :=
  match x with
  | .inl i => inferInstanceAs (DecidableEq (R.LightGroup i))
  | .inr i =>
    fun a b => decidable_of_iff (sameAction C (O.embed (O.kind i.val)) a.val b.val = true)
      ((sameAction_iff C _ _ _).trans Subtype.ext_iff.symm)

variable [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

theorem rows_le_mass : Fintype.card (R.Rows c main O) ≤
    LinearLayout.mass (R.layout c main O D) (R.widthByType c main O D) := by
  rw [R.mass_eq,Fintype.card_congr (R.rowEquiv c main O)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => show 1 ≤ R.weight c main O x from R.positive c main O x)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using h
end Row

end Native
end

end GI.LogSquared.Coordinates

