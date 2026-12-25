module

public import GITheory.Group.Primitive.Triple

@[expose] public section

/-!
# Colors on ordered pairs

Two ordered pairs have the same color when a group element takes one
to the other. For a primitive group, a property constant along every
edge of a non-diagonal color is constant on the whole domain.
-/

namespace GI.Primitive

open Equiv

variable {X G : Type*} [Group G] (H : Subgroup (Perm X))

abbrev action := RightAction.ofPerm H.subtype

theorem primitive_range (ρ : RightAction G X) (hp : ρ.Primitive) :
    (action ρ.toPerm.range).Primitive := by
  refine ⟨?_,hp.nontrivial,?_⟩
  · intro x y
    obtain ⟨g,hg⟩ := hp.transitive x y
    exact ⟨⟨ρ.toPerm g, g, rfl⟩, (ρ.inv_toPerm_apply g x).trans hg⟩
  · intro r hr
    apply hp.partitions
    intro x y he g
    rw [← ρ.inv_toPerm_apply g x, ← ρ.inv_toPerm_apply g y]
    exact hr he ⟨ρ.toPerm g,g,rfl⟩

def pair (a b x y : X) : Prop := ∃ g : H, g.val a = x ∧ g.val b = y

def same (w x y : X) : Prop := pair H w x w y

variable {H} {a b x y z w : X}

theorem pair_refl : pair H a b a b := ⟨1,rfl,rfl⟩

theorem pair_symm (h : pair H a b x y) : pair H x y a b := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact ⟨g⁻¹,g.val.symm_apply_apply _,g.val.symm_apply_apply _⟩

theorem pair_trans (h : pair H a b x y) (k : pair H x y z w) : pair H a b z w := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨l,rfl,rfl⟩ := k
  exact ⟨l*g,rfl,rfl⟩

theorem pair_move (g : H) (a b x y : X) :
    pair H a b x y ↔ pair H a b (g.val x) (g.val y) := by
  have h : pair H x y (g.val x) (g.val y) := ⟨g,rfl,rfl⟩
  exact ⟨fun k => pair_trans k h,fun k => pair_trans k (pair_symm h)⟩

theorem same_refl : same H w x x := pair_refl

theorem same_symm (h : same H w x y) : same H w y x := pair_symm h

theorem same_trans (h : same H w x y) (k : same H w y z) : same H w x z :=
  pair_trans h k

theorem same_move (g : H) (w x y : X) :
    same H w x y ↔ same H (g.val w) (g.val x) (g.val y) := by
  have he : pair H w x (g.val w) (g.val x) := ⟨g,rfl,rfl⟩
  exact ⟨fun h => pair_trans (pair_symm he) ((pair_move g _ _ _ _).mp h),
    fun h => (pair_move g _ _ _ _).mpr (pair_trans he h)⟩

theorem same_root (h : same H w x w) : x = w := by
  obtain ⟨g,hw,hx⟩ := h
  exact g.val.injective (hx.trans hw.symm)

theorem move_point (hp : (action H).Primitive) (x y : X) : ∃ g : H, g.val x = y := by
  obtain ⟨g,hg⟩ := hp.transitive x y
  exact ⟨g⁻¹,hg⟩

theorem pair_constant (hp : (action H).Primitive) (hab : a ≠ b) (P : X → Prop)
    (h : ∀ x y, pair H a b x y → (P x ↔ P y)) (u v : X) : P u ↔ P v := by
  let r : Setoid X := {
    r := fun x y => ∀ g : H, P (g.val x) ↔ P (g.val y)
    iseqv := ⟨fun _ _ => Iff.rfl, fun h g => (h g).symm,
      fun h k g => (h g).trans (k g)⟩ }
  have hi : (action H).Invariant r := by
    intro x y he k g
    exact he (g * k⁻¹)
  rcases hp.partitions r hi with he | he
  · have hr : r a b := fun g => h _ _ ⟨g,rfl,rfl⟩
    rw [he] at hr
    exact False.elim (hab hr)
  · exact Setoid.eq_top_iff.mp he u v 1

variable [Fintype X]

noncomputable def valency (H : Subgroup (Perm X)) (a b : X) := count (same H a b)

theorem row_card (hp : (action H).Primitive) (a b u : X) :
    count (pair H a b u) = valency H a b := by
  obtain ⟨g,hg⟩ := move_point hp u a
  apply count_equiv g.val
  intro y
  rw [pair_move g a b u y,hg]
  rfl

theorem pair_card (hp : (action H).Primitive) (a b : X) :
    count (fun p : X × X => pair H a b p.1 p.2) = Fintype.card X * valency H a b := by
  rw [count_prod, ← sum_const_card]
  exact Finset.sum_congr rfl (fun _ _ => row_card hp _ _ _)

theorem small_pair (hp : (action H).Primitive) (hd : ¬ Double H) :
    ∃ a b : X, a ≠ b ∧ 2 * valency H a b ≤ Fintype.card X := by
  unfold Double at hd
  push Not at hd
  obtain ⟨a,b,x,y,hab,hxy,hno⟩ := hd
  have hnot : ¬ pair H a b x y := by
    rintro ⟨g,hg,hg'⟩
    exact hno g hg hg'
  have he : count (pair H a b a) + count (pair H x y a) ≤ Fintype.card X :=
    count_disjoint (fun _ h k => hnot (pair_trans h (pair_symm k)))
  rw [row_card hp, row_card hp] at he
  by_cases hs : 2 * valency H a b ≤ Fintype.card X
  · exact ⟨a,b,hab,hs⟩
  · exact ⟨x,y,hxy,by omega⟩

end GI.Primitive
