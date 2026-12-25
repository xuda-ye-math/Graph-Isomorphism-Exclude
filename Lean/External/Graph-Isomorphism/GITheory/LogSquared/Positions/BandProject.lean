module

public import GITheory.LogSquared.Positions.BandPure

@[expose] public section

/-!
# A single test detects a moving position or a nontrivial local arrow
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra GI.Position GI.Position.WreathAction Module
variable {G U X : Type} [Group G] [Group U] {f : G →* Wreath U X}
namespace Band
variable (B : Band f)
variable [DecidableEq X]

def project (x : X) : Module.End B.E B.space where
  toFun v y := if y.val = x then v y else 0
  map_add' v w := by funext y; by_cases he : y.val = x <;> simp [he]
  map_smul' c v := by funext y; by_cases he : y.val = x <;> simp [he]

theorem value (x : X) (v : B.space) (y : B.cells) :
    B.project x v y = if y.val = x then v y else 0 := rfl

theorem single [Fintype X] : ∀ v ∈ B.pure, (touched B.project v).card ≤ 1 := by
  rintro _ ⟨⟨x,v⟩,rfl⟩
  refine (Finset.card_le_card (t := {x.val}) ?_).trans_eq (Finset.card_singleton _)
  intro z hz
  apply Finset.mem_singleton.mpr
  by_contra hn
  simp only [touched,Finset.mem_filter,Finset.mem_univ,true_and] at hz
  apply hz
  funext y
  rw [B.value]
  by_cases he : y.val = z
  · have h : y ≠ x := fun hy => hn (he.symm.trans (congrArg Subtype.val hy))
    simp [he,Pi.single_eq_of_ne h]
  simp [he]

def Seen (g : G) (x : X) :=
  ∃ v ∈ B.pure, B.project x (B.action.act g v) ≠ B.project x v

theorem moving {g : G} {x : B.cells} (hx : (f g).outer x.val ≠ x.val)
    (v : B.V) (hv : v ≠ 0) : B.Seen g x.val := by
  refine ⟨Pi.single x v,⟨⟨x,v⟩,rfl⟩,fun he => hv ?_⟩
  have hn : B.shift g x ≠ x := fun h => hx (congrArg Subtype.val h)
  have h := congrFun he x
  simpa only [value,ite_true,B.apply,Pi.single_eq_of_ne hn,Pi.single_eq_same,map_zero]
    using h.symm

theorem local_seen {g : G} {x : B.cells} (hx : (f g).outer x.val = x.val)
    (v : B.V) (hv : B.localAction.act ((f g).base x.val) v ≠ v) : B.Seen g x.val := by
  refine ⟨Pi.single x v,⟨⟨x,v⟩,rfl⟩,fun he => hv ?_⟩
  have hn : B.shift g x = x := Subtype.ext hx
  simpa only [value,ite_true,B.apply,hn,Pi.single_eq_same] using congrFun he x

end Band
end Mixed

end GI.LogSquared.Positions
end

