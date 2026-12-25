module

public import GITheory.LogSquared.Classical.SearchSpace
public import GITheory.LogSquared.Classical.Compare

@[expose] public section

/-!
# Intersecting a spanning list with one linear equation
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

def hull (E : Type*) [Field E] [Module E V] (s : List V) :=
  span E {x | x ∈ s}

def removeAt (f : Dual E V) (x : V) : V →ₗ[E] V :=
  LinearMap.id - f.smulRight ((f x)⁻¹ • x)

theorem removeAt_eq (f : Dual E V) (x y : V) :
    removeAt f x y = y - f y • ((f x)⁻¹ • x) := rfl

theorem removeAt_hull {f : Dual E V} {s : List V} {x : V}
    (hx : x ∈ s) (hn : f x ≠ 0) :
    hull E (s.map (removeAt f x)) = hull E s ⊓ LinearMap.ker f := by
  have e : {z | z ∈ s.map (removeAt f x)} = removeAt f x '' {z | z ∈ s} := by
    ext z
    exact List.mem_map
  unfold hull
  rw [e,← map_span]
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    rw [removeAt_eq]
    refine ⟨sub_mem hv (smul_mem _ _ (smul_mem _ _ (subset_span hx))),?_⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      inv_mul_cancel₀ hn,mul_one,sub_self]
  rintro v ⟨hv,hk⟩
  exact ⟨v,hv,by rw [removeAt_eq,LinearMap.mem_ker.mp hk,zero_smul,sub_zero]⟩

variable [DecidableEq E]

def pivot (f : Dual E V) (s : List V) := s.find? fun x => decide (f x ≠ 0)

def cut (f : Dual E V) (s : List V) : List V :=
  match pivot f s with
  | none => s
  | some x => s.map (removeAt f x)

theorem pivot_hit {f : Dual E V} {s : List V} {x : V} (h : pivot f s = some x) :
    x ∈ s ∧ f x ≠ 0 :=
  ⟨List.mem_of_find?_eq_some h,by
    have hh := List.find?_some (p := fun y => decide (f y ≠ 0)) h
    exact of_decide_eq_true hh⟩

theorem pivot_none {f : Dual E V} {s : List V} (h : pivot f s = none) :
    hull E s ≤ LinearMap.ker f := by
  simp only [pivot,List.find?_eq_none,decide_eq_true_eq,ne_eq,not_not] at h
  exact span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (h x hx))

theorem cut_hull (f : Dual E V) (s : List V) :
    hull E (cut f s) = hull E s ⊓ LinearMap.ker f := by
  unfold cut
  split
  · exact (inf_eq_left.mpr (pivot_none ‹_›)).symm
  · obtain ⟨hx,hn⟩ := pivot_hit (by assumption : pivot f s = some _)
    exact removeAt_hull hx hn

theorem cut_length (f : Dual E V) (s : List V) : (cut f s).length = s.length := by
  unfold cut
  split <;> simp

end GI.LogSquared.Classical.Twist.Data
