module

public import GITheory.Position.Batches.OrbitSpan
public import GIReduce.Algebra.Finite.RowBasis
public import GITheory.Group.Cover

@[expose] public section

/-!
# Computing a full projective cyclic span from generators

Start with the source row and close the current basis under the given
generator lifts. A stationary span is invariant under the generated
group since the subspace action is genuine. Every other step increases
dimension, so one more round than the ambient dimension suffices.
-/

noncomputable section

namespace GI.Position.Batches.Context

open Module GI.FiniteAlgebra

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {n : ℕ} (b : Basis (Fin n) F V) (gs : List H)
  (x : V) {Y : Subgroup H} (hg : listGroup gs = Y)

def enlarge (rs : List V) : List V :=
  rs ++ (gs ×ˢ rs).map fun z => D.action.act z.1 z.2

theorem enlarge_length (rs : List V) :
    (D.enlarge gs rs).length = (1 + gs.length) * rs.length := by
  rw [enlarge,List.length_append,List.length_map,List.length_product,add_mul,one_mul]

theorem enlarge_le (rs : List V) (U : Submodule F V) :
    rowSpan F (D.enlarge gs rs) ≤ U ↔ rowSpan F rs ≤ U ∧
      ∀ g ∈ gs, (rowSpan F rs).map (D.action.act g).toLinearMap ≤ U := by
  constructor
  · intro h
    refine ⟨Submodule.span_le.mpr (fun z hz => h (row_mem (List.mem_append_left _ hz))),
      fun g h₁ => Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr fun z hz => ?_)⟩
    exact h (row_mem (List.mem_append_right _
      (List.mem_map.mpr ⟨(g,z),List.mem_product.mpr ⟨h₁,hz⟩,rfl⟩)))
  · rintro ⟨h,h'⟩
    apply Submodule.span_le.mpr
    intro z hz
    rcases List.mem_append.mp hz with e | e
    · exact h (row_mem e)
    obtain ⟨⟨g,v⟩,hv,rfl⟩ := List.mem_map.mp e
    obtain ⟨h₁,h₂⟩ := List.mem_product.mp hv
    exact h' g h₁ (Submodule.mem_map.mpr ⟨v,row_mem h₂,rfl⟩)

include hg in
theorem enlarge_bound (rs : List V) (hr : rowSpan F rs ≤ D.orbitSpan Y x) :
    rowSpan F (D.enlarge gs rs) ≤ D.orbitSpan Y x := by
  refine (D.enlarge_le _ _ _).mpr ⟨hr,fun g h => ?_⟩
  have h₁ : g ∈ Y := hg ▸ (show g ∈ listGroup gs from Subgroup.subset_closure h)
  exact (Submodule.map_mono hr).trans (D.orbitSpan_preserved Y x g h₁).le

include hg b in
theorem enlarge_stationary (rs : List V) (hx : x ∈ rowSpan F rs)
    (h : rowSpan F (D.enlarge gs rs) ≤ rowSpan F rs) :
    D.orbitSpan Y x ≤ rowSpan F rs := by
  let : Module.Finite F V := Module.Finite.of_basis b
  have h₁ := ((D.enlarge_le gs rs _).mp h).2
  have h₂ : Y ≤ D.action.subspaces.stabilizer (rowSpan F rs) := by
    rw [← hg]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    let e := D.action.act g
    exact Submodule.eq_of_le_of_finrank_eq (h₁ g hg)
      (e.ofSubmodules (rowSpan F rs) _ rfl).finrank_eq.symm
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  have h₃ : (rowSpan F rs).map (D.action.act g).toLinearMap = rowSpan F rs := h₂ hg
  exact h₃.le (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

variable [DecidableEq F]

def iterated : ℕ → List V
  | 0 => [x]
  | k+1 => basisRows b (D.enlarge gs (iterated k))

theorem iterated_span (k : ℕ) :
    rowSpan F (D.iterated b gs x (k+1)) = rowSpan F (D.enlarge gs (D.iterated b gs x k)) :=
  (basisRows_correct b _).2.1

include hg in
theorem iterated_invariant (k : ℕ) :
    let U := rowSpan F (D.iterated b gs x k)
    x ∈ U ∧ U ≤ D.orbitSpan Y x ∧ (D.orbitSpan Y x ≤ U ∨ k ≤ finrank F U) := by
  let : Module.Finite F V := Module.Finite.of_basis b
  induction k with
  | zero =>
    refine ⟨row_mem (by simp [iterated]),Submodule.span_le.mpr ?_,Or.inr (Nat.zero_le _)⟩
    intro z hz
    change z ∈ D.iterated b gs x 0 at hz
    simp only [iterated,List.mem_singleton] at hz
    exact hz.symm ▸ D.source_mem Y x
  | succ k ih =>
    obtain ⟨hx,hu,hd⟩ := ih
    dsimp only
    rw [D.iterated_span]
    let rs := D.iterated b gs x k
    have hle := ((D.enlarge_le gs rs _).mp le_rfl).1
    refine ⟨hle hx,D.enlarge_bound gs x hg rs hu,?_⟩
    by_cases h : rowSpan F (D.enlarge gs rs) ≤ rowSpan F rs
    · exact Or.inl ((D.enlarge_stationary b gs x hg rs hx h).trans hle)
    · rcases hd with ha | ha
      · exact Or.inl (ha.trans hle)
      exact Or.inr (lt_of_le_of_lt ha (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge hle h)))

def spanRows : List V := D.iterated b gs x (n+1)

include hg in
theorem spanRows_correct :
    let rs := D.spanRows b gs x
    rs.length ≤ n ∧ LinearIndependent F rs.get ∧ rowSpan F rs = D.orbitSpan Y x := by
  let : Module.Finite F V := Module.Finite.of_basis b
  obtain ⟨_,hu,h⟩ := D.iterated_invariant b gs x hg (n+1)
  have hle := (rowSpan F (D.iterated b gs x (n+1))).finrank_le
  rw [finrank_eq_card_basis b,Fintype.card_fin] at hle
  have hb := basisRows_correct b (D.enlarge gs (D.iterated b gs x n))
  exact ⟨hb.1,hb.2.2,le_antisymm hu (h.resolve_right (Nat.not_succ_le_self n ∘
    fun h => h.trans hle))⟩

end GI.Position.Batches.Context
