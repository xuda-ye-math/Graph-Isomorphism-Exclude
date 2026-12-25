module

public import GITheory.Group.Sift.Schreier

@[expose] public section

/-!
# Schreier lists with a bounded orbit search

The domain needs decidable equality but need not be enumerable. The
procedure stops on the first stable round. An oversized expansion is
discarded before the next round, so the failure case is bounded too.
-/

namespace GI.Tables.Bounded

open GI.Sift

variable {G X : Type*} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X) (s : List G)

def expandOnce (R : List G) := prune ρ x (expand s R)

def search (cap : ℕ) : ℕ → List G → Option (List G)
  | 0, _ => none
  | fuel + 1, R =>
    let T := expandOnce ρ x s R
    if T.length ≤ R.length then some R
    else if T.length ≤ cap then search cap fuel T
    else none

def representatives (cap : ℕ) := search ρ x s cap cap [1]

variable {ρ x s} {cap fuel n : ℕ} {R : List G}

theorem search_success (h : search ρ x s cap fuel (stages ρ x s n) = some R)
    (hb : (stages ρ x s n).length ≤ cap) :
    R.length ≤ cap ∧ ∃ m, R = stages ρ x s m ∧
      (stages ρ x s (m+1)).length ≤ (stages ρ x s m).length := by
  induction fuel generalizing n with
  | zero => contradiction
  | succ k ih =>
    simp only [search] at h
    split at h
    · cases Option.some.inj h
      exact ⟨hb, n, rfl, ‹_›⟩
    split at h
    · exact ih (n := n + 1) h ‹_›
    contradiction

theorem search_complete (hb : ∀ m, (stages ρ x s m).length ≤ cap)
    (hf : cap < fuel + (stages ρ x s n).length) :
    ∃ T, search ρ x s cap fuel (stages ρ x s n) = some T := by
  induction fuel generalizing n with
  | zero => have := hb n; omega
  | succ k ih =>
    simp only [search]
    split
    · exact ⟨_, rfl⟩
    rename_i h
    have hle : (expandOnce ρ x s (stages ρ x s n)).length ≤ cap := hb (n + 1)
    rw [ite_eq_left hle]
    apply ih (n := n + 1)
    change ¬ (stages ρ x s (n+1)).length ≤ (stages ρ x s n).length at h
    omega

theorem representatives_complete (hb : ∀ m, (stages ρ x s m).length ≤ cap) :
    ∃ T, representatives ρ x s cap = some T :=
  search_complete (n := 0) hb (by rw [stages, List.length_singleton]; omega)

structure Transversal (ρ : RightAction G X) (x : X) (s R : List G) : Prop where
  one : 1 ∈ R
  inside : ∀ r ∈ R, r ∈ listGroup s
  complete : ∀ g ∈ listGroup s, ∃ r ∈ R, ρ.act x r = ρ.act x g

theorem representatives_valid (h : representatives ρ x s cap = some R) :
    R.length ≤ cap ∧ Transversal ρ x s R := by
  cases cap with
  | zero => contradiction
  | succ k =>
    obtain ⟨hle, m, rfl, ht⟩ := search_success (n := 0) h (by simp [stages])
    refine ⟨hle, stages_one _ _ _ _, stages_inside _ _ _ _, ?_⟩
    intro g hg
    rw [← reached_card, ← reached_card] at ht
    have he := Finset.eq_of_subset_of_card_le (reached_mono ρ x s m) ht
    exact (mem_reached _ _ _).mp (reached_saturated ρ x s he.ge hg)

theorem generated (h : Transversal ρ x s R) {g : G} (hg : g ∈ listGroup s) :
    residual ρ x R g ∈ listGroup (schreierList ρ x s R) := by
  apply word_induction hg
  · simp [residual]
  · intro t ht a ha ih
    let r := representative ρ x R t
    have hr : r ∈ R := representative_mem ρ x h.one t
    have he : ρ.act x r = ρ.act x t := representative_image ρ x (h.complete _ ht)
    have hm : representative ρ x R (r * a) = representative ρ x R (t * a) :=
      representative_congr ρ x R (by rw [ρ.act_mul, ρ.act_mul, he])
    have hs : residual ρ x R (r * a) ∈ listGroup (schreierList ρ x s R) :=
      Subgroup.subset_closure (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)
    have hh := (listGroup (schreierList ρ x s R)).mul_mem ih hs
    change t * r⁻¹ * (r * a * (representative ρ x R (r * a))⁻¹) ∈ _ at hh
    rw [hm] at hh
    simpa [residual, mul_assoc] using hh

theorem schreier_correct (h : Transversal ρ x s R) :
    listGroup (schreierList ρ x s R) = listGroup s ⊓ ρ.stabilizer x := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨r, hr, hmemb⟩ := List.mem_flatMap.mp hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmemb
    have hm := (listGroup s).mul_mem (h.inside _ hr) (letters_mem ha)
    exact ⟨(listGroup s).mul_mem hm ((listGroup s).inv_mem
      (h.inside _ (representative_mem _ _ h.one _))), residual_fixed _ _ (h.complete _ hm)⟩
  · intro g hg
    have he := generated h hg.1
    rw [residual, representative_fixed _ _ _ hg.2, inv_one, mul_one] at he
    exact he

def stabilize (ρ : RightAction G X) (x : X) (s : List G) (cap : ℕ) : Option (List G) :=
  (representatives ρ x s cap).map (schreierList ρ x s)

theorem stabilize_correct {l : List G} (h : stabilize ρ x s cap = some l) :
    listGroup l = listGroup s ⊓ ρ.stabilizer x ∧ l.length ≤ cap * (2 * s.length) := by
  obtain ⟨T, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := representatives_valid ht
  rw [schreierList_length]
  exact ⟨schreier_correct he.2, Nat.mul_le_mul_right _ he.1⟩

theorem stabilize_complete (hb : ∀ m, (stages ρ x s m).length ≤ cap) :
    ∃ l, stabilize ρ x s cap = some l := by
  obtain ⟨T, ht⟩ := representatives_complete hb
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨T, ht, rfl⟩⟩

end GI.Tables.Bounded
