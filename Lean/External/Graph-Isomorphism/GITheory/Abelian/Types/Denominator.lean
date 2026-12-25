module

public import GITheory.Abelian.Types.SynchronizedSource

@[expose] public section

/-!
# Denominator generators from the individual kernels

The full denominator consists of independent tuples of invisible lifts.
Insert each local kernel list on its own coordinate. No product of
enumerated groups or repeated intersections of subgroups are needed.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [Finite V] [Fintype (Index ρ H)]

theorem kernel_family (f : Index ρ H → H) :
    p.separately ρ f ∈ (p.denote ρ).ker ↔ ∀ a, f a ∈ (component a).left.ker := by
  rw [p.denote_kernel,and_iff_right (show p.outer ρ (p.separately ρ f) = 1 from rfl)]
  exact forall_congr' fun a => (restrict_kernel (part_stable a) (f a)).symm

variable [DecidableEq (Index ρ H)] (rows : List (Index ρ H))
    (k : Index ρ H → List H)

def denominator := rows.flatMap fun a => (k a).map (p.single ρ a)

omit [Finite V] [Fintype (Index ρ H)] in
theorem denominator_length (m : ℕ) (h : ∀ a, (k a).length ≤ m) :
    (p.denominator ρ rows k).length ≤ rows.length * m := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    rw [denominator,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,add_comm (s.length * _)]
    exact Nat.add_le_add (h a) ih

theorem denominator_eq (hr : ∀ a, a ∈ rows)
    (hk : ∀ a, listGroup (k a) = (component a).left.ker) :
    listGroup (p.denominator ρ rows k) = (p.denote ρ).ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    apply (p.kernel_family ρ (Pi.mulSingle a g)).mpr
    intro b
    by_cases hb : b = a
    · subst b
      rw [Pi.mulSingle_eq_same,← hk]
      exact Subgroup.subset_closure hg
    · rw [Pi.mulSingle_eq_of_ne hb]
      exact Subgroup.one_mem _
  · intro z hz
    have ho : z ∈ (p.outer ρ).ker := ((p.denote_kernel ρ z).mp hz).1
    obtain ⟨f,rfl⟩ := (p.separately_range ρ).ge ho
    change f ∈ (listGroup (p.denominator ρ rows k)).comap (p.separately ρ)
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro a
    have hs : listGroup (k a) ≤ (listGroup (p.denominator ρ rows k)).comap (p.single ρ a) := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨a,hr a,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)
    exact hs ((hk a).ge ((p.kernel_family ρ f).mp hz a))

end GI.Abelian.Types.Projection
