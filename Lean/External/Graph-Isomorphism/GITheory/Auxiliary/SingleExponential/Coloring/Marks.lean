module

public import GITheory.Group.Primitive.Order
public import GITheory.Auxiliary.SingleExponential.Forest.Wide

@[expose] public section

/-!
# A low-cost distinguishing coloring for primitive actions

Retain a membership color and a numbered set of points. For a doubly
transitive group, minimize the good remaining set first, then fix a
representative triple inside it. This ensures that every remaining
candidate preserves the selected ternary relation. Neither the subset
nor the marked points need to be found by an algorithm.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Primitive

variable {X : Type*} [Fintype X] {H : Subgroup (Perm X)}

def Distinguishes {A : Type*} (f : A → Perm X) (B : Finset X) : Prop :=
  ∀ g, (∀ x ∈ B, f g x = x) → f g = 1

theorem small {A : Type*} (f : A → Perm X) (hn : Fintype.card X ≤ 2^96) :
    ∃ B : Finset X, height (Fintype.card X) * B.card ≤ 97 * Fintype.card X ∧
      Distinguishes f B := by
  have h := Nat.log_mono_right (b := 2) hn
  rw [Nat.log_pow (by decide)] at h
  refine ⟨Finset.univ,?_,fun g e => Perm.ext fun x => e x (Finset.mem_univ x)⟩
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ (by unfold height; omega)

theorem nondouble (hp : (action H).Primitive) (hd : ¬ Double H) :
    ∃ B : Finset X, height (Fintype.card X) * B.card ≤ 97 * Fintype.card X ∧
      Distinguishes (fun g : H => g.val) B := by
  by_cases hn : 2^96 < Fintype.card X
  · let R := fun u v x y => x = y ∧ ¬ same H x u v
    have hm (u v : X) (huv : u ≠ v) : Many (R u v) :=
      many_diagonal (P := fun w => ¬ same H w u v)
        (trials_bound hn (fourth_root hp hd huv)) (fun _ h => ⟨rfl,h⟩)
    obtain ⟨B,hb,hh⟩ := small_set R hm
    refine ⟨B,by omega,?_⟩
    intro g hg
    apply Perm.ext
    intro u
    by_contra he
    obtain ⟨x,hx,y,hy,hr⟩ := hh u (g.val u) (Ne.symm he)
    exact hr.2 ⟨g,hg x hx,rfl⟩
  exact small _ (le_of_not_gt hn)

theorem triple {A : Type*} (f : A → Perm X) (hd : Double H)
    (ht : ¬ Triple H) (hr : ∀ i, Respects H (f i)) :
    ∃ B : Finset X, height (Fintype.card X) * B.card ≤ 97 * Fintype.card X ∧
      Distinguishes f B := by
  classical
  by_cases hn : 2^96 < Fintype.card X
  · obtain ⟨a,b,c,ha,hs⟩ := small_orbit hd ht
    have hp : 0 < count (orbit3 H a b c a b) := count_pos (x := c) orbit3_refl
    obtain ⟨B,hb,hh⟩ := small_set _ ((orbit3_ternary H ha).many hd ha.1 hp hs hn)
    refine ⟨insert a (insert b (insert c B)),?_,?_⟩
    · have hk : (insert a (insert b (insert c B))).card ≤ B.card + 3 := by
        have := Finset.card_insert_le c B
        have := Finset.card_insert_le b (insert c B)
        have := Finset.card_insert_le a (insert b (insert c B))
        omega
      have hm := Forest.height_le (show 0 < Fintype.card X by omega)
      apply (Nat.mul_le_mul_left _ hk).trans
      rw [Nat.mul_add, Nat.mul_comm _ 3]
      omega
    · intro g hg
      apply Perm.ext
      intro u
      by_contra he
      obtain ⟨x,hx,y,hy,hyes,hno⟩ := hh u (f g u) (Ne.symm he)
      have h := (hr g a b c x y u).mp hyes
      rw [hg a (by simp), hg b (by simp), hg c (by simp), hg x (by simp [hx]),
        hg y (by simp [hy])] at h
      exact hno h
  exact small _ (le_of_not_gt hn)

theorem double [Nontrivial X] [DecidableEq X] (hd : Double H)
    (hna : ¬ alternatingGroup X ≤ H) :
    ∃ (S : Set X) (B : Finset S), height (Nat.card S) * B.card ≤ 97 * Nat.card S ∧
      ∀ g : setwise H S, (∀ x ∈ B, restrict H S g x = x) → g = 1 := by
  classical
  obtain ⟨S,hs,hmin⟩ := (Set.toFinite {S | Good H S}).exists_minimal ⟨_,Good.univ hd⟩
  change Good H S at hs
  obtain ⟨x,_,_⟩ := @exists_pair_ne S hs.pair
  have hi := restrict_injective hd hna hs.extend ⟨x.val,x.property⟩
  have hb : ∃ B : Finset S, height (Fintype.card S) * B.card ≤ 97 * Fintype.card S ∧
      Distinguishes (restrict H S) B := by
    by_cases hn : 2 < Fintype.card S
    · exact triple _ hs.double (hs.not_triple (fun _ ht hle => hmin ht hle) hn)
        restrict_respects
    exact small _ (by omega)
  obtain ⟨B,hb,hf⟩ := hb
  rw [← Nat.card_eq_fintype_card (α := S)] at hb
  exact ⟨S,B,hb,fun g hg => hi ((hf g hg).trans (map_one _).symm)⟩

structure Marks (H : Subgroup (Perm X)) where
  S : Set X
  B : Finset X
  inside : ∀ x ∈ B, x ∈ S
  budget : height (Nat.card S) * B.card ≤ 97 * Nat.card S
  fixed : ∀ g ∈ H, (∀ x, x ∈ S ↔ g x ∈ S) → (∀ x ∈ B, g x = x) → g = 1

theorem marks [DecidableEq X] (hp : (action H).Primitive) (hna : ¬ alternatingGroup X ≤ H) :
    Nonempty (Marks H) := by
  have := hp.nontrivial
  by_cases hd : Double H
  · obtain ⟨S,B,hb,hf⟩ := double hd hna
    refine ⟨⟨S,B.map ⟨Subtype.val,Subtype.val_injective⟩,?_,?_,?_⟩⟩
    · intro x hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      exact u.property
    · rwa [Finset.card_map]
    · intro g hg hs hm
      exact congrArg Subtype.val (hf ⟨g,hg,hs⟩ fun x hx =>
        Subtype.ext (hm _ (Finset.mem_map_of_mem _ hx)))
  obtain ⟨B,hb,hf⟩ := nondouble hp hd
  refine ⟨⟨Set.univ,B,fun _ _ => Set.mem_univ _,?_,fun g hg _ => hf ⟨g,hg⟩⟩⟩
  rwa [Nat.card_congr (Equiv.Set.univ X), Nat.card_eq_fintype_card]

end GI.Auxiliary.SingleExponential.Coloring
