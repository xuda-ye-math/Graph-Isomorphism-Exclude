module

public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Graph pairs in the right-domain orbit search

A generator can be a pair on the graph of a homomorphism or act trivially
on the right domain. The latter letters only reproduce images reached in
the previous round. Pruning discards those steps before the next round.
-/

namespace GI

namespace Sift

theorem prune_append_cases {G X : Type*} [Group G] [DecidableEq X]
    (ρ : RightAction G X) (x : X) (l t : List G) {r : G} (hr : r ∈ prune ρ x (l ++ t)) :
    r ∈ l ∨ (r ∈ t ∧ ∀ a ∈ l, ρ.act x r ≠ ρ.act x a) := by
  induction l with
  | nil =>
    exact Or.inr ⟨(prune_sublist ρ x t).subset hr,by simp⟩
  | cons a l ih =>
    rw [List.cons_append,prune,List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact Or.inl List.mem_cons_self
    obtain ⟨hr,he⟩ := List.mem_filter.mp hr
    rcases ih hr with hl | ⟨ht,hne⟩
    · exact Or.inl (List.mem_cons_of_mem _ hl)
    exact Or.inr ⟨ht,List.forall_mem_cons.mpr ⟨of_decide_eq_true he,hne⟩⟩

end Sift

namespace Paired

open Sift

variable {G H X Y : Type*} [Group G] [Group H] {f : H →* G} {s : List (G × H)}

/-- Each entry records a genuine graph pair or a kernel correction. -/
def Split (f : H →* G) (s : List (G × H)) : Prop :=
  ∀ p ∈ s, p.1 = f p.2 ∨ p.2 = 1

namespace Split

theorem letters_split (hs : Split f s) {p : G × H} (hp : p ∈ letters s) :
    p.1 = f p.2 ∨ p.2 = 1 := by
  rcases List.mem_append.mp hp with h | h
  · exact hs p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  rcases hs q hq with he | he
  · left
    change q.1⁻¹ = f q.2⁻¹
    rw [he,map_inv]
  right
  change q.2⁻¹ = 1
  rw [he,inv_one]

theorem graph_mul {p q : G × H} (hp : p.1 = f p.2) (hq : q.1 = f q.2) :
    (p*q).1 = f (p*q).2 := by
  change p.1 * q.1 = f (p.2 * q.2)
  rw [hp,hq,map_mul]

theorem graph_inv {p : G × H} (hp : p.1 = f p.2) : (p⁻¹).1 = f (p⁻¹).2 := by
  change p.1⁻¹ = f p.2⁻¹
  rw [hp,map_inv]

variable [DecidableEq X] [DecidableEq Y] (ρ : RightAction G X) (σ : RightAction H Y)
  (y : Y)

theorem fixing_split (hs : Split f s) :
    Split f (fixing (action ρ σ) (.inr y) s) :=
  fun p hp => hs p (List.mem_filter.mp hp).1

theorem graph_stage (hs : Split f s) (n : ℕ) :
    ∀ p ∈ stages (action ρ σ) (.inr y) s n, p.1 = f p.2 := by
  induction n with
  | zero =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (map_one f).symm
  | succ n ih =>
    intro p hp
    rw [stages,expand] at hp
    rcases prune_append_cases _ _ _ _ hp with h | ⟨h,hnew⟩
    · exact ih p h
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    rcases hs.letters_split ha with he | he
    · exact graph_mul (ih r hr) he
    exfalso
    apply hnew r hr
    change Sum.inr (σ.act y (r.2 * a.2)) = Sum.inr (σ.act y r.2)
    rw [he,mul_one]

variable [Fintype X] [Fintype Y]

theorem graph_orbit (hs : Split f s) {p : G × H}
    (hp : p ∈ orbitReps (action ρ σ) (.inr y) s) : p.1 = f p.2 :=
  hs.graph_stage ρ σ y _ p hp

theorem graph_representative (hs : Split f s) (p : G × H) :
    let r := representative (action ρ σ) (.inr y) (orbitReps (action ρ σ) (.inr y) s) p
    r.1 = f r.2 :=
  hs.graph_orbit ρ σ y (representative_mem _ _ (orbitReps_one _ _ _) p)

end Split
end Paired
end GI
