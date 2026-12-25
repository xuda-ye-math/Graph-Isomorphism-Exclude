module

public import GITheory.Group.Services.Search.Domain

@[expose] public section

/-!
# A coset representative meeting prescribed point images

Each point is imposed by a transversal search and one compressed
point stabilizer. The requested images need not form a permutation.
-/

namespace GI.Service

variable {G X : Type*} [Group G]

def Found (o : Option G) (P : Set G) : Prop :=
  (∀ g ∈ o, g ∈ P) ∧ (∀ g ∈ P, ∃ y, y ∈ o)

namespace Domain

variable (D : Domain G X) (s : List G) (u : G)

def target (l : List (X × X)) : Set G :=
  {g | g ∈ RightSet (listGroup s) u ∧ ∀ p ∈ l, D.ρ.act p.1 g = p.2}

variable [Fintype X] [DecidableEq X] [DecidableEq G]

def seek : List (X × X) → List G → G → Option G
  | [], _, v => some v
  | (x,y) :: l, t, v =>
    match (Sift.orbitReps D.ρ x t).find? (fun r => decide (D.ρ.act x (r*v) = y)) with
    | none => none
    | some r => seek l (D.fix x t) (r*v)

theorem impose {x y : X} {r : G} (hr : r ∈ listGroup s)
    (he : D.ρ.act x (r*u) = y) (l : List (X × X)) :
    D.target s u ((x,y)::l) = D.target (D.fix x s) (r*u) l := by
  ext g
  rw [target,target,Set.mem_ofPred_eq,Set.mem_ofPred_eq,D.fix_eq,List.forall_mem_cons,
    rightSet_eq_of_mem ((mul_mem_rightSet r u _).mpr hr)]
  change g * (r*u)⁻¹ ∈ listGroup s ∧ D.ρ.act x g = y ∧ _ ↔
    (g * (r*u)⁻¹ ∈ listGroup s ∧ D.ρ.act x (g*(r*u)⁻¹) = x) ∧ _
  rw [D.ρ.act_mul,D.ρ.act_eq_iff _ _ (r*u)⁻¹,inv_inv,he,and_assoc,eq_comm (a := y)]

theorem seek_correct (l : List (X × X)) : Found (D.seek l s u) (D.target s u l) := by
  induction l generalizing s u with
  | nil =>
    rw [seek]
    exact ⟨fun g hg => by
      have : g = u := (Option.some.inj hg).symm
      subst g
      exact ⟨mem_rightSet_self _ _,by simp⟩, fun _ _ => ⟨u,rfl⟩⟩
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    rw [seek]
    split
    · rename_i h
      refine ⟨fun _ hg => (by cases hg),?_⟩
      intro g hg
      obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete D.ρ x s (mem_rightSet.mp hg.1)
      apply False.elim
      apply List.find?_eq_none.mp h r hr
      apply decide_eq_true
      rw [D.ρ.act_mul,he,← D.ρ.act_mul,inv_mul_cancel_right]
      exact hg.2 (x,y) List.mem_cons_self
    rename_i r h
    have hm := Sift.orbitReps_inside D.ρ x s r (List.mem_of_find?_eq_some h)
    have he := List.find?_some h
    rw [D.impose s u hm (of_decide_eq_true he) l]
    exact ih _ _

end Domain
end GI.Service
