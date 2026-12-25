module

public import GITheory.Abelian.Types.Factors

@[expose] public section

/-!
# Support and dimension charging for local modules

The summands may have different dimensions and need not be semisimple for
the normal subgroup. Every charged incidence uses the dimension of a distinct
simple factor in the corresponding local flag.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {S : Submodule F M} [Finite V]

theorem local_charge [Finite M] {S : Submodule F M} (hs : Semisimple ρ H) (hS : StableOn σ H S)
    (s : Finset (Index ρ H)) (h : ∀ a ∈ s, Occurs σ S a) :
    ∑ a ∈ s, degree a ≤ finrank F S := by
  classical
  by_cases hz : S = ⊥
  · have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
      (h a ha).nonzero hz
    rw [he,Finset.sum_empty]
    exact Nat.zero_le _
  obtain ⟨B,st⟩ := predecessor hS hz
  by_cases he : ∀ a ∈ s, Occurs σ B a
  · exact (local_charge hs st.small s he).trans (Submodule.finrank_mono st.strict.le)
  push Not at he
  obtain ⟨a,ha,hn⟩ := he
  have hA := st.realizes (h a ha) hn
  have hB (b : Index ρ H) (hb : b ∈ s.erase a) : Occurs σ B b := by
    obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
    by_contra hn'
    exact hne (Realizes.unique hs hS (st.realizes (h b hb) hn') hA)
  rw [← Finset.add_sum_erase _ _ ha,← hA.rank]
  exact Nat.add_le_add_left (local_charge hs st.small _ hB) _
termination_by finrank F S
decreasing_by all_goals exact Submodule.finrank_lt_finrank_of_lt st.strict

variable {I : Type*} {L : I → Submodule F M} {a : Index ρ H}

theorem occurs_sum (hL : ∀ i, StableOn σ H (L i)) (s : Finset I) :
    Occurs σ (s.sup L) a ↔ ∃ i ∈ s, Occurs σ (L i) a := by
  classical
  have hsum (t : Finset I) : StableOn σ H (t.sup L) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      intro g _ x hx
      rw [show x = 0 from hx,map_zero]
      exact Submodule.zero_mem _
    | @insert i t _ ih =>
      rw [Finset.sup_insert]
      exact (hL i).sup ih
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact iff_of_false (fun h => h.nonzero rfl) (by simp)
  | @insert i s _ ih =>
    rw [Finset.sup_insert,occurs_sup (hL i) (hsum s)]
    refine (or_congr Iff.rfl ih).trans ?_
    simp only [Finset.mem_insert,or_and_right,exists_or,exists_eq_left]

/-- The ambient local layer contains a subquotient isomorphic to the
specified simple action. No invariant splitting of the quotient is assumed. -/
def Section (σ : LinearRight F G M) (S : Submodule F M) (ρ : LinearRight F G V)
    (H : Subgroup G) : Prop :=
  ∃ A ≤ S, StableOn σ H A ∧ ∃ f : M →ₗ[F] V, Respects σ ρ H A f ∧ A.map f = ⊤

theorem Section.occurs (h : Section σ S ρ H) (a : Index ρ H) : Occurs σ S a := by
  obtain ⟨A,hA,ha,f,hf,he⟩ := h
  have hs := (simple_spec a).1.stable
  refine ⟨A ⊓ (simple a).comap f,inf_le_left.trans hA,?_,f,hf.mono inf_le_left,?_⟩
  · intro g hg x hx
    refine ⟨ha g hg x hx.1,Submodule.mem_comap.mpr ?_⟩
    rw [hf g hg x hx.1]
    exact hs g hg _ hx.2
  · refine le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_right) ?_
    intro v hv
    obtain ⟨x,hx,rfl⟩ := he.ge (show v ∈ ⊤ from trivial)
    exact ⟨x,⟨hx,hv⟩,rfl⟩

theorem Section.support [Finite I] (h : Section σ (⨆ i, L i) ρ H)
    (hL : ∀ i, StableOn σ H (L i)) (a : Index ρ H) :
    ∃ i, Occurs σ (L i) a := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨i,_,hi⟩ := (occurs_sum hL Finset.univ (a := a)).mp (by
    simpa only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_true] using h.occurs a)
  exact ⟨i,hi⟩

end GI.Abelian.Types
