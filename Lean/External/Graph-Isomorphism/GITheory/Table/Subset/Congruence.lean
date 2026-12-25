module

public import GITheory.Table.Subset.Grouping

@[expose] public section

/-!
# Agreement on the active portion of a table
-/

namespace GI.Tables.Subset

variable {G X : Type*} [Group G] {m : ℕ}
  {T U : Table G (Finset X)}

def Agree (m : ℕ) (T U : Table G (Finset X)) : Prop :=
  ∀ i j, i.card ≤ m → j.card ≤ m → T i j = U i j

theorem Agree.good (h : Agree m T U) (hu : Good U m) : Good T m := by
  intro i i' j j' hi hi' hj hj' g a b hg ha hb
  rw [h _ _ hi hj] at hg
  rw [h _ _ hi' hj] at ha
  rw [h _ _ hi' hj'] at hb
  rw [h _ _ hi hj']
  exact hu hi hi' hj hj' hg ha hb

theorem Agree.matches (h : Agree m T U) (ρ : RightAction G X) :
    Match ρ T m = Match ρ U m := by
  ext g
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [h _ _ hi ((card_act ρ i g).trans_le hi)]

end GI.Tables.Subset
