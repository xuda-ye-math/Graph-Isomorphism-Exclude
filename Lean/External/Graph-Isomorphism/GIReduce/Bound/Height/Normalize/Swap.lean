module

public import GIReduce.Bound.Height.Normalize.Rows

@[expose] public section

/-!
# Interchanging the two sides of the shifted comparison

Every feasible offset fixes the row partition. Hence at a common
top, equality on one row of either member of a pair is equivalent
to equality on that row of the other member. Only the input offset
is inverted on swapping the sides.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (u : Perm n) {p q : A.Product B}

theorem keeps_owner (hp : p ∈ A.equality B u) (y : Fin n) :
    x.P.owner (u y) = x.P.owner y := by
  have h : x.P.owner (A.projection.value p.1 y) =
      x.P.rows (A.projection.read p.1) (x.P.owner y) :=
    A.projection.value_moves p.1 y
  rw [hp.2,hp.1,Equiv.Perm.mul_apply] at h
  apply (x.P.rows (B.projection.read p.2)).injective
  exact (B.projection.value_moves p.2 (u y)).symm.trans h

theorem equality_swap (hp : p ∈ A.equality B u) :
    p.swap ∈ B.equality A u⁻¹ := by
  refine ⟨hp.1.symm,?_⟩
  change B.projection.value p.2 = A.projection.value p.1 * u⁻¹
  rw [hp.2,mul_inv_cancel_right]

theorem swap_equality (hp : p.swap ∈ B.equality A u⁻¹) :
    p ∈ A.equality B u := by
  have h := B.equality_swap A u⁻¹ hp
  rw [inv_inv,Prod.swap_swap] at h
  exact h

theorem row_swap (hp : p ∈ A.equality B u) (hq : q ∈ A.equality B u)
    (i : Fin k) (h : ∀ y, x.P.owner y = i → A.projection.value q.1 y = A.projection.value p.1 y) :
    ∀ y, x.P.owner y = i → B.projection.value q.2 y = B.projection.value p.2 y := by
  intro y hy
  obtain ⟨v,rfl⟩ := u.surjective y
  rw [A.keeps_owner B u hp] at hy
  have he := h v hy
  rw [hp.2,hq.2,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at he
  exact he

variable (X : Set (A.Product B))

theorem swap_sub (hx : X ⊆ A.equality B u) :
    Prod.swap ⁻¹' X ⊆ B.equality A u⁻¹ := fun _ hp => A.equality_swap B u (hx hp)

theorem swap_full (hx : X ⊆ A.equality B u) (hr : A.FullRows B u X) :
    B.FullRows A u⁻¹ (Prod.swap ⁻¹' X) := by
  rintro p ⟨hp,⟨t,ht,he⟩,hs⟩
  have hp' : p.swap ∈ A.equality B u := A.swap_equality B u hp
  have ht' : t.swap ∈ A.equality B u := hx ht
  refine hr ⟨hp',⟨t.swap,ht,ht'.1.symm.trans (he.trans hp'.1)⟩,fun i => ?_⟩
  obtain ⟨b,hb,hu,hv⟩ := hs i
  have hb' : b.swap ∈ A.equality B u := hx hb
  exact ⟨b.swap,hb,hb'.1.symm.trans (hu.trans hp'.1),A.row_swap B u hp' hb' i hv⟩

end GI.Faithful.Linked.Presented.Side
