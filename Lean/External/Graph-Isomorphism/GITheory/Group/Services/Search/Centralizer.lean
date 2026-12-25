module

public import GITheory.Group.Services.Search.Collect
public import GITheory.Group.Services.Search.Regular

@[expose] public section

/-!
# Computing a centralizer in one coset

The algorithm returns either the empty answer or generators and a
representative for the full intersection of the coset with the
centralizer of its subgroup. The ambient action must be faithful.
-/

namespace GI.Service

variable {G X : Type*} [Group G]

def accepts : Option (List G × G) → Set G
  | none => ∅
  | some (s,u) => RightSet (listGroup s) u

namespace Domain

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X) (t : List G)

def visit : List X → List G → G → Option (List G × G)
  | [], s, u => some (s,u)
  | x :: l, s, u =>
    let R := D.trials t x s u
    match R with
    | [] => none
    | w :: rs => visit l (D.join t x s w (w::rs)) w

theorem visit_correct (l : List X) (s : List G) (u : G) (hle : listGroup s ≤ listGroup t)
    (g : G) : g ∈ accepts (D.visit t l s u) ↔
      g ∈ RightSet (listGroup s) u ∧ ∀ x ∈ l, D.Local (listGroup t) x g := by
  induction l generalizing s u with
  | nil => simp [visit,accepts]
  | cons x l ih =>
    rw [visit,List.forall_mem_cons]
    cases he : D.trials t x s u with
    | nil =>
      refine ⟨fun h => (by cases h),?_⟩
      rintro ⟨hm,hg,_⟩
      obtain ⟨r,hr,_⟩ := D.trial_covers t x s u ⟨hm,hg⟩
      rw [he] at hr
      cases hr
    | cons w rs =>
      have hw : w ∈ D.trials t x s u := he.symm ▸ List.mem_cons_self
      have hj := D.join_eq t x s u hle w hw
      rw [he] at hj
      have hsub : listGroup (D.join t x s w (w::rs)) ≤ listGroup t := by
        intro z hz
        have hr : z*w ∈ D.eligible (listGroup t) x s u := hj ▸
          (mul_mem_rightSet _ _ _).mpr hz
        have hu := hr.1
        rw [rightSet_eq_of_mem (D.trial_mem t x s u hw).1,mul_mem_rightSet] at hu
        exact hle hu
      rw [ih _ _ hsub,hj,eligible,Set.mem_ofPred_eq,and_assoc]

theorem visit_bound (l : List X) (s : List G) (u : G) (hs : s.length ≤ Fintype.card X ^ 2)
    {a : List G × G} (ha : D.visit t l s u = some a) :
    a.1.length ≤ Fintype.card X ^ 2 := by
  induction l generalizing s u with
  | nil => rw [visit,Option.some.injEq] at ha; subst a; exact hs
  | cons x l ih =>
    rw [visit] at ha
    cases he : D.trials t x s u with
    | nil => simp [he] at ha
    | cons w rs =>
      rw [he] at ha
      exact ih _ w (D.reduce_bound _) ha

def centralize (u : G) := D.visit t D.points (D.reduce t) u

theorem centralize_iff (u g : G) :
    g ∈ accepts (D.centralize t u) ↔ g*u⁻¹ ∈ listGroup t ∧
      g ∈ Subgroup.centralizer (listGroup t : Set G) := by
  rw [centralize,D.visit_correct _ _ _ _ (D.reduce_eq _).le,D.reduce_eq,
    mem_rightSet,Subgroup.mem_centralizer_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha
    apply D.ρ.eq_of_act_eq D.faithful
    intro x
    rw [D.ρ.act_mul,D.ρ.act_mul]
    exact h x (D.covers _) _ ha
  intro h x _ a ha
  rw [← D.ρ.act_mul,← D.ρ.act_mul,h a ha]

theorem centralize_bound (u : G) {a : List G × G} (h : D.centralize t u = some a) :
    a.1.length ≤ Fintype.card X ^ 2 :=
  D.visit_bound _ _ _ _ (D.reduce_bound _) h

end Domain
end GI.Service
