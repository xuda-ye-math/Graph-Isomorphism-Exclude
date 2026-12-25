module

public import GITheory.Table.Label.Join

@[expose] public section

/-!
# Preserving local order and active counts on a summand

For each cluster included in a larger marked action compare the
entire fiber. A code by the original local action gives the order
bound. Direct surjections give the two cardinality bounds.
-/

namespace GI.Tables.Label.Marking

open Join

variable {H : Type} [Group H]

structure Part (A B : Marking H) where
  point : Fin A.n → Fin B.n
  cluster : Fin A.m ↪ Fin B.m
  full : ∀ j y, B.layer.parent y = cluster j → ∃ x, A.layer.parent x = j ∧ point x = y
  act : ∀ x g, B.points.act (point x) g = point (A.points.act x g)
  move : ∀ j g, B.parents.act (cluster j) g = cluster (A.parents.act j g)
  mark : ∀ x, point x ∈ B.active ↔ x ∈ A.active

namespace Part

variable {A B : Marking H} (f : Part A B) (i : Fin A.m)

theorem size :
    (B.layer.children (f.cluster i)).points.length ≤ (A.layer.children i).points.length := by
  rw [Layer.fiber_length,Layer.fiber_length]
  apply Finset.card_le_card_of_surjOn f.point
  intro y hy
  obtain ⟨x,hx,he⟩ := f.full i y (Finset.mem_filter.mp hy).2
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,he⟩

theorem active :
    (B.active.filter fun y => B.layer.parent y = f.cluster i).card ≤
      (A.active.filter fun x => A.layer.parent x = i).card := by
  apply Finset.card_le_card_of_surjOn f.point
  intro y hy
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := f.full i y hb
  exact ⟨x,Finset.mem_filter.mpr ⟨(f.mark x).mp ha,hx⟩,rfl⟩

def project (g : B.parents.stabilizer (f.cluster i)) : A.parents.stabilizer i :=
  ⟨g.val,f.cluster.injective ((f.move i g.val).symm.trans g.property)⟩

theorem order :
    Nat.card (B.layer.children (f.cluster i)).action.toPerm.range ≤
      Nat.card (A.layer.children i).action.toPerm.range := by
  apply B.layer.order_by (f.cluster i)
    ((A.layer.children i).action.toPerm.rangeRestrict ∘ f.project i)
  intro g h he y hy
  obtain ⟨x,hx,rfl⟩ := f.full i y hy
  rw [f.act,f.act]
  exact congrArg _ ((A.layer.same_local i _ _).mp (congrArg Subtype.val he) x hx)

end Part

variable (A B : Marking H)

def first : Part A (A.join B) where
  point := left B.n
  cluster := ⟨left B.m,left_injective B.m⟩
  full i y hy := by
    change parent A B y = left B.m i at hy
    rcases Join.cases y with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [parent_left] at hy
      exact ⟨x,left_injective B.m hy,rfl⟩
    · rw [parent_right] at hy
      exact False.elim (separate _ _ hy.symm)
  act := act_left A.points B.points
  move := act_left A.parents B.parents
  mark := A.mem_left B

def second : Part B (A.join B) where
  point := right A.n
  cluster := ⟨right A.m,right_injective A.m⟩
  full i y hy := by
    change parent A B y = right A.m i at hy
    rcases Join.cases y with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [parent_left] at hy
      exact False.elim (separate _ _ hy)
    · rw [parent_right] at hy
      exact ⟨x,right_injective A.m hy,rfl⟩
  act := act_right A.points B.points
  move := act_right A.parents B.parents
  mark := A.mem_right B

end GI.Tables.Label.Marking
