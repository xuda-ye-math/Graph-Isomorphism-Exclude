module

public import GITheory.Auxiliary.SingleExponential.Operators.Restriction

@[expose] public section

/-!
# A small invariant space outside a prescribed subalgebra

The trial spaces have three forms, each given by a vector or linear
equations in the original coordinates. No trial requires solving for
a unit or enumerating the acting group. In a successful trial every
basis vector has a small orbit span and at least one escapes.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open GI.FiniteAlgebra Components Forest Module Submodule Equiv
open scoped commutatorElement

variable {F G A X : Type} [Field F] [Group G] [Ring A] [Algebra F A]
    [Fintype X] [DecidableEq X] (π : G →* Perm X)
    (ρ : G →* A ≃ₐ[F] A) (J : Subalgebra F A)

def bound (s a : ℕ) := 2 ^ (8003 * s) * a ^ 3

def Good (s : ℕ) (z : A) :=
  z ∉ J ∧ finrank F (orbit ρ z) ≤ bound s (finrank F J)

section Candidates

variable [Fintype (Label A)]

inductive Candidate : Submodule F A → Prop
  | indicator (e : Label A) (u v : Coloring.Domain X) :
      Candidate (F ∙ column ρ π e u v)
  | corner (e : Label A) : Candidate (slab e F)
  | twisted (e : Label A) (a b : G) (ha : Short π a) (hb : Short π b) :
      Candidate (slab e F ⊓ inter ρ ⁅a,b⁆)

variable [Finite A]

private theorem indicator_rank (hp : J ≠ ⊤) (e : Label A) (u v : Coloring.Domain X)
    (z : A) (hz : z ∈ F ∙ column ρ π e u v) :
    finrank F (orbit ρ z) ≤ bound (Fintype.card X) (finrank F J) := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
  have h : orbit ρ (a • column ρ π e u v) ≤ orbit ρ (column ρ π e u v) := by
    apply orbit_le
    intro g
    rw [map_smul]
    exact Submodule.smul_mem _ a (mem_orbit _ _ _)
  have _ : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with hs | hn
    · exact (hp (Subsingleton.elim _ _)).elim
    exact hn
  exact (Submodule.finrank_mono h).trans ((column_rank ρ π e u v).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos Module.finrank_pos)))

variable [IsSemisimpleRing A]

theorem witness_space (hinj : Function.Injective π) (hp : J ≠ ⊤) :
    ∃ V, Candidate π ρ V ∧ ¬ V ≤ J.toSubmodule ∧
      ∀ z ∈ V, finrank F (orbit ρ z) ≤ bound (Fintype.card X) (finrank F J) := by
  by_cases he : ∀ i : Label A, i.val ∈ J
  · obtain ⟨e,hm⟩ := missing_corner J hp he
    let L := stabilizer ρ e
    let _ := Finite.of_injective π hinj
    obtain ⟨U,hU,hj,hr⟩ := simple (π.comp L.subtype) (hinj.comp L.subtype_injective)
      (localAction ρ e) _ hm
    refine ⟨U.map (embed e F),?_,?_,?_⟩
    · rcases hU with rfl | ⟨a,b,ha,hb,rfl⟩
      · rw [embed_top]
        exact .corner e
      rw [embed_inter]
      exact .twisted e a.val b.val ha hb
    · exact fun h => hj fun z hz => (mem_project J e (he e) z).mpr (h ⟨z,hz,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    refine (restrict ρ z.val L).trans (Nat.mul_le_mul
      (stabilizer_index ρ J he e) ((local_rank ρ e z).trans (hr z hz)) |>.trans ?_)
    have hh : 2 ^ (244 * Fintype.card X) ≤ 2 ^ (8003 * Fintype.card X) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
    rw [bound,pow_succ (finrank F J) 2, mul_comm (finrank F J),mul_assoc]
    exact Nat.mul_le_mul hh (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (project_rank J e) _))
  push Not at he
  obtain ⟨e,he⟩ := he
  obtain ⟨u,v,hu⟩ := missing ρ J π e hinj he
  exact ⟨_,.indicator e u v,fun h => hu (h (mem_span_singleton_self _)),
    indicator_rank π ρ J hp e u v⟩

theorem witness (hinj : Function.Injective π) (hp : J ≠ ⊤)
    (s : List A) (hs : ∀ V, Candidate π ρ V →
      V ≤ span F {z | z ∈ s ∧ z ∈ V}) :
    ∃ z ∈ s, Good ρ J (Fintype.card X) z := by
  obtain ⟨V,hV,hn,hr⟩ := witness_space π ρ J hinj hp
  by_contra! h
  apply hn
  refine (hs V hV).trans (span_le.mpr ?_)
  rintro z ⟨hz,hv⟩
  exact by_contra fun hj => h z hz ⟨hj,hr z hv⟩

end Candidates

theorem exists_small [Finite A] [IsSemisimpleRing A] (hinj : Function.Injective π)
    (hp : J ≠ ⊤) :
    ∃ T : Submodule F A, 1 ∈ T ∧ ¬ T ≤ J.toSubmodule ∧
      (∀ g z, z ∈ T → ρ g z ∈ T) ∧
      finrank F T ≤ bound (Fintype.card X) (finrank F J) + 1 := by
  let _ := Fintype.ofFinite (Label A)
  obtain ⟨V,_,hn,hr⟩ := witness_space π ρ J hinj hp
  obtain ⟨z,hz,hj⟩ := Set.not_subset.mp hn
  exact ⟨test ρ z, unit ρ z, fun h => hj (h (seed ρ z)),invariant ρ z,
    (test_rank ρ z).trans (Nat.add_le_add_right (hr z hz) _)⟩

end GI.Auxiliary.SingleExponential.Operators.Escape
