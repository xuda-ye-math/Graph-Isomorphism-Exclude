module

public import GITheory.Group.Services.Search.Small

@[expose] public section

/-!
# Listing the centralizer of a pair stabilizer

Use one centralizer search in each orbit coset. There are at most n²
cosets and the measure bound supplies a common enumeration cap n³.
-/

namespace GI.Service.Domain

open Subgroup

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (x y : X)

def pairList := D.fix y (D.fix x s)

def pairReps := Sift.orbitReps (D.ρ.prod D.ρ) (x,y) s

def centralList := (D.pairReps s x y).flatMap fun r =>
  unpack (D.centralize (D.pairList s x y) r) (Fintype.card X ^ 3)

variable (hs : listGroup s = ⊤)

include hs in
theorem pairList_eq : listGroup (D.pairList s x y) = pair D.ρ x y := by
  rw [pairList,D.fix_eq,D.fix_eq,hs,top_inf_eq]

omit [DecidableEq G] in
theorem pairReps_length : (D.pairReps s x y).length ≤ Fintype.card X ^ 2 := by
  rw [pow_two,← Fintype.card_prod]
  exact Sift.orbitReps_length _ _ _

include hs in
omit [DecidableEq G] in
theorem pairReps_cover (g : G) :
    ∃ r ∈ D.pairReps s x y, g*r⁻¹ ∈ pair D.ρ x y := by
  obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete (D.ρ.prod D.ρ) (x,y) s
    (show g ∈ listGroup s from hs.symm ▸ mem_top _)
  rw [RightAction.prod_act,RightAction.prod_act,Prod.mk.injEq] at he
  refine ⟨r,hr,?_⟩
  simp only at he
  rw [pair,mem_inf]
  exact ⟨by rw [RightAction.mem_stabilizer,D.ρ.act_mul,← he.1,D.ρ.act_inv],
    by rw [RightAction.mem_stabilizer,D.ρ.act_mul,← he.2,D.ρ.act_inv]⟩

variable (hp : D.ρ.Primitive)

include hs hp

theorem part (r : G) :
    let l := unpack (D.centralize (D.pairList s x y) r) (Fintype.card X ^ 3)
    l.length ≤ Fintype.card X ^ 3 ∧
      ∀ g, g ∈ l ↔ g*r⁻¹ ∈ pair D.ρ x y ∧ g ∈ centralizer (pair D.ρ x y : Set G) := by
  have : Finite G := Finite.of_injective _ D.faithful
  let C := centralizer (pair D.ρ x y : Set G)
  have hm : Nat.card C ≤ Fintype.card X ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact pair_bound hp D.faithful x y
  have hl : accepts (D.centralize (D.pairList s x y) r) ⊆ (C : Set G) := by
    intro g hg
    rw [D.centralize_iff,D.pairList_eq s x y hs] at hg
    exact hg.2
  obtain ⟨hh,he⟩ := unpack_correct _ _ _ hl hm
  exact ⟨hh,fun g => by rw [he,D.centralize_iff,D.pairList_eq s x y hs]⟩

theorem centralList_iff (g : G) :
    g ∈ D.centralList s x y ↔ g ∈ centralizer (pair D.ρ x y : Set G) := by
  rw [centralList,List.mem_flatMap]
  constructor
  · rintro ⟨r,_,hr⟩
    exact (((D.part s x y hs hp r).2 g).mp hr).2
  intro hg
  obtain ⟨r,hr,hh⟩ := D.pairReps_cover s x y hs g
  exact ⟨r,hr,((D.part s x y hs hp r).2 _).mpr ⟨hh,hg⟩⟩

theorem centralList_length : (D.centralList s x y).length ≤ Fintype.card X ^ 5 := by
  let f := fun r => unpack (D.centralize (D.pairList s x y) r) (Fintype.card X ^ 3)
  have hl (l : List G) : (l.flatMap f).length ≤ l.length * Fintype.card X ^ 3 := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (D.part s x y hs hp r).1
  rw [show 5 = 2+3 from rfl,pow_add]
  exact (hl _).trans (Nat.mul_le_mul_right _ (D.pairReps_length s x y))

end GI.Service.Domain
