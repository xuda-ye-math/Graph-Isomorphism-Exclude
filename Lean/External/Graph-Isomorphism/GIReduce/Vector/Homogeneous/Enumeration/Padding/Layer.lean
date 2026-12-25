module

public import GITheory.Table.Label.Columns
public import GITheory.Table.Label.Join
public import GIReduce.Table.Label.Mixed

@[expose] public section

/-!
# Inert labels for sparse clusters

A short cluster keeps its complete unpadded action. A longer cluster
receives one inert point in each of v+1 additional columns, so that the
solver will use its permutation list even at the cover's larger class
parameter. A second copy of the parent set receives all unused points
and an entire inert column of its own. Each of its local images is trivial.
-/

namespace GI.Vector.Homogeneous.Terminal.Padding

open GI.Tables GI.Tables.Label GI.Tables.Label.Marking GI.Tables.Label.Columns

variable {H : Type} [Group H] {n m : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (d v : ℕ)

abbrev parents (σ : RightAction H (Fin m)) := Join.action σ σ

abbrev extra (v m : ℕ) := (v+1) * (m+m)

def points (ρ : RightAction H (Fin n)) (σ : RightAction H (Fin m)) (v : ℕ) :=
  Join.action ρ (copies (fun _ : Fin (v+1) => MonoidHom.id H) (parents σ))

abbrev original (x : Fin n) := Join.left (extra v m) x

abbrev inert (i : Fin (v+1)) (j : Fin (m+m)) := Join.right n (tag i j)

def route (j : Fin (m+m)) : Fin (m+m) :=
  match finSumFinEquiv.symm j with
  | .inl a => if (p.children a).points.length ≤ d then Join.right m a else Join.left m a
  | .inr a => Join.right m a

def parent (x : Fin (n + extra v m)) : Fin (m+m) :=
  match finSumFinEquiv.symm x with
  | .inl i => Join.left m (p.parent i)
  | .inr y => route p d (point y)

theorem route_left (j : Fin m) : route p d (Join.left m j) =
    if (p.children j).points.length ≤ d then Join.right m j else Join.left m j := by
  simp only [route,Join.left,finSumFinEquiv.symm_apply_apply]

theorem route_right (j : Fin m) : route p d (Join.right m j) = Join.right m j := by
  simp only [route,Join.right,finSumFinEquiv.symm_apply_apply]

theorem parent_original (x : Fin n) :
    parent p d v (original (m := m) v x) = Join.left m (p.parent x) := by
  simp only [parent,original,Join.left,finSumFinEquiv.symm_apply_apply]

theorem parent_inert (i : Fin (v+1)) (j : Fin (m+m)) :
    parent p d v (inert (n := n) v i j) = route p d j := by
  simp only [parent,inert,Join.right,finSumFinEquiv.symm_apply_apply,point_tag]

theorem act_original (x : Fin n) (g : H) :
    (points ρ σ v).act (original (m := m) v x) g = original (m := m) v (ρ.act x g) :=
  Join.act_left _ _ _ _

theorem act_inert (i : Fin (v+1)) (j : Fin (m+m)) (g : H) :
    (points ρ σ v).act (inert (n := n) v i j) g =
      inert (n := n) v i ((parents σ).act j g) := by
  rw [points,inert,Join.act_right,act]
  rfl

theorem length_act (j : Fin m) (g : H) :
    (p.children (σ.act j g)).points.length = (p.children j).points.length := by
  rw [Layer.fiber_length,Layer.fiber_length]
  apply Finset.card_bij' (fun x _ => ρ.act x g⁻¹) (fun x _ => ρ.act x g)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _,by rw [p.respects,hx.2,σ.act_inv]⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _,by rw [p.respects,hx.2]⟩
  · intro x _
    rw [← ρ.act_mul,inv_mul_cancel,ρ.act_one]
  · intro x _
    exact ρ.act_inv _ _

theorem route_act (j : Fin (m+m)) (g : H) :
    route p d ((parents σ).act j g) = (parents σ).act (route p d j) g := by
  rcases Join.cases j with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [parents,Join.act_left,route_left,route_left,length_act]
    split
    · exact (Join.act_right σ σ a g).symm
    exact (Join.act_left σ σ a g).symm
  rw [parents,Join.act_right,route_right,route_right,Join.act_right]

theorem cases (y : Fin (n + extra v m)) :
    (∃ x, y = original (m := m) v x) ∨ ∃ i j, y = inert (n := n) (m := m) v i j := by
  rcases Join.cases y with h|⟨j,rfl⟩
  · exact Or.inl h
  obtain ⟨i,j,rfl⟩ := exists_tag j
  exact Or.inr ⟨i,j,rfl⟩

def layer : Layer (points ρ σ v) (parents σ) where
  parent := parent p d v
  covers j := by
    rcases Join.cases j with ⟨a,rfl⟩|⟨a,rfl⟩
    · obtain ⟨x,rfl⟩ := p.covers a
      exact ⟨_,parent_original p d v x⟩
    exact ⟨_,(parent_inert p d v 0 _).trans (route_right p d a)⟩
  respects y g := by
    rcases cases v y with ⟨x,rfl⟩|⟨i,j,rfl⟩
    · rw [act_original,parent_original,parent_original,p.respects]
      exact (Join.act_left σ σ _ g).symm
    rw [act_inert,parent_inert,parent_inert,route_act]

end GI.Vector.Homogeneous.Terminal.Padding
