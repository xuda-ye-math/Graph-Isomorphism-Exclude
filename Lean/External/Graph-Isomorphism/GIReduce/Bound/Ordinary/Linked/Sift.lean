module

public import GIReduce.Bound.Ordinary.Linked.Data

@[expose] public section

/-!
# Recovering supported actions by sifting

For a list L first take the kernel of the top map restricted to L.
Sift again, fixing the requested points, extending the base by the
faithful cover. In particular we compute one independent support
subgroup for every row.
-/

namespace GI.Faithful.Linked.Input

open GI.Sift

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)

def joint := (RightAction.ofPerm t.cover).sum t.S.points

abbrev tailPoints (m n : ℕ) := (List.finRange m).map (Sum.inl : Fin m → Fin m ⊕ Fin n)

theorem base (p : List (Fin n)) (K : Subgroup G) :
    IsBase t.joint (p.map Sum.inr ++ tailPoints m n) K := by
  apply RightAction.sum_base_of_faithful _ _ _ _ List.mem_finRange
  rw [RightAction.toPerm_ofPerm]
  exact t.faithful

def fix (p : List (Fin n)) (l : List G) :=
  fastPointwise t.joint (p.map Sum.inr) (tailPoints m n) (t.lift l).kernel

theorem fix_eq (p : List (Fin n)) (l : List G) {A : Set (Fin n)}
    (hp : ∀ x, x ∈ p ↔ x ∈ A) :
    listGroup (t.fix p l) = listGroup l ⊓ t.S.fixing A := by
  ext g
  rw [fix,fastPointwise_correct _ _ _ (t.base p _),(t.lift _).kernel_eq,
    List.forall_mem_map]
  change ((g ∈ listGroup l ∧ t.S.top g = 1) ∧
    ∀ x ∈ p, Sum.inr (α := Fin m) (t.S.points.act x g) = Sum.inr x) ↔
    g ∈ listGroup l ∧ t.S.top g = 1 ∧ ∀ x ∈ A, t.S.points.act x g = x
  simp only [hp,Sum.inr.injEq,and_assoc]

theorem fix_length (p : List (Fin n)) (l : List G) :
    (t.fix p l).length ≤ l.length + (s+m)*(m+s) + (p.length+m)*(m+n) := by
  have h := fastPointwise_length _ _ _ (t.base p (listGroup (t.lift l).kernel))
  simp only [tailPoints,List.length_map,List.length_finRange,Fintype.card_sum,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (t.lift_size l) _)

def support (i : Fin k) := t.fix (t.other i) t.generators

theorem support_eq (i : Fin k) : listGroup (t.support i) = t.S.supported i := by
  rw [support,t.fix_eq _ _ (t.mem_other i),t.generated,top_inf_eq]

def hidden := t.fix t.active t.generators

theorem hidden_eq : listGroup t.hidden = t.S.invisible := by
  rw [hidden,t.fix_eq _ _ t.mem_active,t.generated,top_inf_eq]

def adjust (i : Fin k) (g : G) :=
  recover t.joint ((t.points i).map Sum.inr) (tailPoints m n) (t.support i) g

theorem adjust_mem (i : Fin k) (g : G) : t.adjust i g ∈ t.S.supported i := by
  rw [← t.support_eq]
  exact recover_mem _ _ _ (t.base _ _) _

theorem adjust_eq (hi : t.S.Independent) (i : Fin k) (g : G) (hg : t.S.top g = 1)
    (x : Fin n) (hx : x ∈ t.S.fiber i) : t.S.points.act x (t.adjust i g) = t.S.points.act x g := by
  obtain ⟨h,hh,he⟩ := hi i g hg
  rw [← t.support_eq] at hh
  have hr := recover_agrees (g := g) _ _ _ (t.base (t.points i) _) hh (by
    rw [List.forall_mem_map]
    exact fun y hy => congrArg Sum.inr (he y ((t.mem_points _ _).mp hy)))
  exact Sum.inr.inj (hr _ (List.mem_map.mpr ⟨x,(t.mem_points _ _).mpr hx,rfl⟩))

end GI.Faithful.Linked.Input
