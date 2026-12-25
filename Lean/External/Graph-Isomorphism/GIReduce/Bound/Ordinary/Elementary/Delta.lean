module

public import GIReduce.Bound.Ordinary.Elementary.Subquotient

@[expose] public section

/-!
# Computing the span of all differences

Use the supplied group generators and the given spanning vectors.
The elements whose differences land in a fixed submodule form a
subgroup, even if the submodule itself was not assumed invariant.
-/

namespace GI.Faithful.Ordinary.Elementary.Delta

open GI.FiniteAlgebra

variable {G V K : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : LinearRight K G V) (c : Coordinates K V) (s : List G)

def fixed (S : Submodule K V) : Subgroup G where
  carrier := {g | ∀ x, ρ.act g x - x ∈ S}
  one_mem' x := by rw [ρ.act_one,sub_self]; exact S.zero_mem
  mul_mem' {g h} hg hh x := by
    rw [ρ.act_mul]
    simpa only [sub_add_sub_cancel] using S.add_mem (hh (ρ.act g x)) (hg x)
  inv_mem' {g} hg x := by
    have ht := S.neg_mem (hg (ρ.act g⁻¹ x))
    rwa [← ρ.act_mul,inv_mul_cancel,ρ.act_one,neg_sub] at ht

def rows := s.flatMap fun g => c.gens.map fun x => ρ.act g x - x

def span := rowSpan K (rows ρ c s)

theorem length : (rows ρ c s).length = s.length * c.gens.length := by
  induction s with
  | nil => simp [rows]
  | cons g s ih =>
    rw [rows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + _) ih

theorem minimal (S : Submodule K V)
    (h : ∀ g ∈ s, ∀ x, ρ.act g x - x ∈ S) : span ρ c s ≤ S := by
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
  exact h g hg x

theorem generated : listGroup s ≤ fixed ρ (span ρ c s) := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have h : rowSpan K c.gens ≤ (span ρ c s).comap (ρ.act g - LinearMap.id) := by
    apply Submodule.span_le.mpr
    intro x hx
    exact row_mem (List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  rw [c.spans] at h
  exact fun x => h (Submodule.mem_top (x := x))

theorem move (t : List G) (g : G)
    (h : ∀ a ∈ s, g⁻¹ * a * g ∈ fixed ρ (span ρ c t)) :
    (span ρ c s).map (ρ.act g) ≤ span ρ c t := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply minimal
  intro a ha x
  rw [Submodule.mem_comap,map_sub]
  have ht : ρ.act (g⁻¹ * a * g) (ρ.act g x) - ρ.act g x ∈ span ρ c t :=
    h a ha (ρ.act g x)
  rwa [← ρ.act_mul,← mul_assoc,mul_inv_cancel_left,ρ.act_mul] at ht

end GI.Faithful.Ordinary.Elementary.Delta
