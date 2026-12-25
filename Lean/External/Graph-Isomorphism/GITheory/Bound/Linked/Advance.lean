module

public import GITheory.Bound.Linked.Stage

@[expose] public section

/-!
# Updating the right coset after one round

At radius zero there is no constraint. Each subsequent comparison
is made on the entire expanded ball. The answer at radius r already
contains every later solution. Thus a nonempty right coset gives
exactly the next search group and the required target shift.
-/

namespace GI.Faithful.Linked.Parts

variable {G Q I X P C : Type*} [Group G] [Group Q] [DecidableEq P] [Fintype I]
    (S : System G Q I X) (A : Parts S.rows P) (i : I) (r : ℕ) (a b : X → C)

def rooted : Set (S.isotropy i) :=
  {g | r ≠ 0 → ∀ j ∈ A.ball i r, S.holds a b j g.val}

theorem rooted_zero : A.rooted S i 0 a b = Set.univ := by
  ext g
  exact ⟨fun _ => trivial,fun _ h => (h rfl).elim⟩

theorem rooted_succ (g : S.isotropy i) :
    g ∈ A.rooted S i (r+1) a b ↔ ∀ j ∈ A.ball i (r+1), S.holds a b j g.val :=
  ⟨fun h => h (Nat.succ_ne_zero _),fun h _ => h⟩

theorem next_le : A.rooted S i (r+1) a b ⊆ A.rooted S i r a b :=
  fun g hg _ j hj => (A.rooted_succ _ _ _ _ _ g).mp hg j (A.grows _ hj)

variable {z : GeneratorCoset (S.isotropy i)}

theorem reached (hz : z.solutions = A.rooted S i r a b) :
    A.Reached S i r (listGroup z.generators) a := by
  have hr : z.rep ∈ A.rooted S i r a b := hz ▸
    (show z.rep ∈ z.solutions from mem_rightSet_self _ _)
  constructor
  · intro g _ hf
    rw [← mul_mem_rightSet g z.rep (listGroup z.generators),← GeneratorCoset.solutions,hz]
    intro hn j hj x hx
    rw [Subgroup.coe_mul,S.points.act_mul,hf _ hj _ hx]
    exact hr hn j hj x hx
  intro g hg hf j hj x hx
  by_cases h : r = 0
  · rw [h,ball,Finset.mem_singleton] at hj
    subst j
    exact congrArg a (hf x hx).symm
  have hm : g.val * z.rep ∈ z.solutions := (mul_mem_rightSet _ _ _).mpr g.property
  rw [hz] at hm
  have he := hm h j hj x hx
  rw [Subgroup.coe_mul,S.points.act_mul] at he
  exact he.trans (hr h j hj _ (S.preserve hg hx)).symm

variable [DecidablePred (· ∈ S.fiber i)]

theorem next_iff (hz : z.solutions = A.rooted S i r a b) (g : S.isotropy i) :
    g ∈ A.rooted S i (r+1) a b ↔
      ∃ u : listGroup z.generators,
        u ∈ A.roundMatches S i r _ a (fun x => b (S.points.act x z.rep.val)) ∧
          u.val = g*z.rep⁻¹ := by
  have h (u : listGroup z.generators) :
      u ∈ A.roundMatches S i r _ a (fun x => b (S.points.act x z.rep.val)) ↔
        u.val*z.rep ∈ A.rooted S i (r+1) a b := by
    rw [A.round_iff,A.rooted_succ]
    simp only [System.holds,Subgroup.coe_mul,S.points.act_mul]
  constructor
  · intro hg
    have he := A.next_le S i r a b hg
    rw [← hz,GeneratorCoset.solutions,mem_rightSet] at he
    exact ⟨⟨_,he⟩,(h _).mpr (by simpa only [inv_mul_cancel_right] using hg),rfl⟩
  rintro ⟨u,hu,he⟩
  have hw := (h _).mp hu
  rwa [he,inv_mul_cancel_right] at hw

end GI.Faithful.Linked.Parts
