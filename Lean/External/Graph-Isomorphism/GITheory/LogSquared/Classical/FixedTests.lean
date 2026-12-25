module

public import GITheory.LogSquared.Classical.Pivot

@[expose] public section

/-!
# Solving the stabilizer equations in the original dual coordinates
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable [DecidableEq E]

def solve (s : List V) : List (Dual E V) → List V
  | [] => s
  | f :: fs => solve (cut f s) fs

theorem solve_length (s : List V) (fs : List (Dual E V)) : (solve s fs).length = s.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => rw [solve,ih,cut_length]

theorem solve_mem (s : List V) (fs : List (Dual E V)) (x : V) :
    x ∈ hull E (solve s fs) ↔ x ∈ hull E s ∧ ∀ f ∈ fs, f x = 0 := by
  induction fs generalizing s with
  | nil => simp [solve]
  | cons f fs ih =>
    rw [solve,ih,cut_hull,mem_inf,LinearMap.mem_ker]
    simp [and_assoc]

variable {G I : Type*} [Group G] [MulAction G I] [DecidableEq I]
    (ρ : G →* (V ≃ₗ[E] V))

def tests (t : List G) (i : I) (s : List V) : List (Dual E (Dual E V)) :=
  (t.filter (fun g => decide (g • i = i))).flatMap fun g =>
    s.map fun x => Dual.eval E V (ρ g x - x)

omit [DecidableEq E] in
theorem tests_length (t : List G) (i : I) (s : List V) :
    (tests ρ t i s).length ≤ t.length * s.length := by
  induction t with
  | nil => simp [tests]
  | cons g t ih =>
    rw [List.length_cons,Nat.add_mul,one_mul]
    unfold tests at *
    rw [List.filter_cons]
    split
    · rw [List.flatMap_cons,List.length_append,List.length_map]; omega
    omega

omit [DecidableEq E] in
theorem tests_iff {t : List G} (ht : ∀ g, g ∈ t) (i : I) {s : List V}
    (hs : Spans E s) (f : Dual E V) :
    (∀ a ∈ tests ρ t i s, a f = 0) ↔ f ∈ fixed ρ (fun g j => g • j) i := by
  simp only [tests,List.forall_mem_flatMap,List.mem_filter,decide_eq_true_eq,
    List.forall_mem_map,ht,true_and]
  constructor
  · intro h g hg x
    let u := f.comp (ρ g).toLinearMap - f
    have he : span E {x | x ∈ s} ≤ LinearMap.ker u := by
      refine span_le.mpr fun y hy => LinearMap.mem_ker.mpr ?_
      change f (ρ g y) - f y = 0
      rw [← map_sub]
      exact h g hg y hy
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he (show x ∈ span E {x | x ∈ s} by
      rw [hs]; exact mem_top)))
  intro h g hg x _
  change f (ρ g x - x) = 0
  rw [map_sub,h g hg x,sub_self]

theorem fixed_solve {t : List G} (ht : ∀ g, g ∈ t) (i : I) {s : List V}
    (hs : Spans E s) {fs : List (Dual E V)} (hf : Spans E fs) :
    hull E (solve fs (tests ρ t i s)) = fixed ρ (fun g j => g • j) i := by
  ext f
  rw [solve_mem,tests_iff ρ ht i hs,hull,hf]
  exact and_iff_right mem_top

end GI.LogSquared.Classical.Twist.Data
