module

public import GIReduce.Vector.Homogeneous.Enumeration.Padding.Layer

@[expose] public section

/-!
# Local orders after padding

An element fixing the new parent fixes every inert point in that fiber.
The only remaining information is its original permutation on the old
fiber, if one is present. This gives the required order comparison.
-/

namespace GI.Vector.Homogeneous.Terminal.Padding

open GI.Tables GI.Tables.Label GI.Tables.Label.Marking GI.Tables.Label.Columns

variable {H : Type} [Group H] {n m : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (d v : ℕ)


theorem inert_fixed (g : H) (i : Fin (v+1)) (j : Fin (m+m))
    (h : (parents σ).act (route p d j) g = route p d j) :
    (points ρ σ v).act (inert (n := n) v i j) g = inert (n := n) v i j := by
  rw [act_inert]
  apply congrArg (inert (n := n) v i)
  rcases Join.cases j with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [route_left] at h
    split at h
    · rw [parents,Join.act_right] at h
      rw [parents,Join.act_left,Join.right_injective _ h]
    exact h
  rw [route_right] at h
  exact h

theorem blank (j : Fin (m+m)) (g : (parents σ).stabilizer j)
    (i : Fin (v+1)) (a : Fin (m+m)) (h : parent p d v (inert (n := n) v i a) = j) :
    (points ρ σ v).act (inert (n := n) v i a) g.val = inert (n := n) v i a := by
  rw [parent_inert] at h
  exact inert_fixed p d v _ _ _ (by rw [h]; exact g.property)

theorem order_right (j : Fin m) :
    Nat.card ((layer p d v).children (Join.right m j)).action.toPerm.range ≤ 1 := by
  apply le_trans (b := Nat.card Unit) _ (by simp [Nat.card_eq_fintype_card])
  apply (layer p d v).order_by _ (fun _ => ())
  intro g h _ x hx
  rcases cases v x with ⟨x,rfl⟩|⟨i,a,rfl⟩
  · exact False.elim (Join.separate _ _ ((parent_original p d v _).symm.trans hx))
  exact (blank p d v _ g i a hx).trans (blank p d v _ h i a hx).symm

def restrict (j : Fin m) (g : (parents σ).stabilizer (Join.left m j)) : σ.stabilizer j :=
  ⟨g.val,Join.left_injective _ ((Join.act_left σ σ j g.val).symm.trans g.property)⟩

theorem order_left (j : Fin m) :
    Nat.card ((layer p d v).children (Join.left m j)).action.toPerm.range ≤
      Nat.card (p.children j).action.toPerm.range := by
  apply (layer p d v).order_by _ ((p.children j).action.toPerm.rangeRestrict ∘ restrict j)
  intro g h he x hx
  rcases cases v x with ⟨x,rfl⟩|⟨i,a,rfl⟩
  · rw [act_original,act_original]
    exact congrArg (original (m := m) v)
      ((p.same_local j _ _).mp (congrArg Subtype.val he) x
        (Join.left_injective _ ((parent_original p d v _).symm.trans hx)))
  exact (blank p d v _ g i a hx).trans (blank p d v _ h i a hx).symm

theorem long (j : Fin (m+m)) :
    v + 1 ≤ ((layer p d v).children (route p d j)).points.length := by
  rw [Layer.fiber_length]
  apply le_trans (show v + 1 ≤ (Finset.univ : Finset (Fin (v + 1))).card by simp)
  apply Finset.card_le_card_of_injOn (fun i => inert (n := n) v i j)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,parent_inert p d v i j⟩
  intro i _ l _ he
  exact (column_tag i j).symm.trans
    ((congrArg column (Join.right_injective _ he)).trans (column_tag l j))

theorem short (j : Fin m) (hs : (p.children j).points.length ≤ d) :
    ((layer p d v).children (Join.left m j)).points.length ≤ d := by
  apply le_trans _ hs
  rw [Layer.fiber_length,Layer.fiber_length]
  let e : Fin n ↪ Fin (n + extra v m) := ⟨_,Join.left_injective _⟩
  apply le_trans (b := ((Finset.univ.filter (fun x => p.parent x = j)).map e).card) _
    (Finset.card_map _).le
  apply Finset.card_le_card
  intro y hy
  have hx : parent p d v y = Join.left m j := (Finset.mem_filter.mp hy).2
  rcases cases v y with ⟨x,rfl⟩|⟨i,a,rfl⟩
  · rw [parent_original] at hx
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Join.left_injective _ hx⟩,rfl⟩
  rw [parent_inert] at hx
  rcases Join.cases a with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [route_left] at hx
    split at hx
    · exact False.elim (Join.separate _ _ hx.symm)
    rename_i h
    exact False.elim (h ((Join.left_injective _ hx).symm ▸ hs))
  rw [route_right] at hx
  exact False.elim (Join.separate _ _ hx.symm)

end GI.Vector.Homogeneous.Terminal.Padding
