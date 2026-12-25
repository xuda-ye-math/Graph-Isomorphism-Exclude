module

public import GITheory.Algebra.Finite.FixedQuotient
public import GIReduce.Algebra.Finite.Quotient

@[expose] public section

/-!
# Finding a fixed direction by row reduction

The search operates on ambient vectors. For every generator `g` it imposes
the vanishing of the normal form of `g(v)-v` modulo the already constructed
rows. A first row with nonzero normal form supplies the next direction.
-/

namespace GI.FiniteAlgebra.Transport

open Module

variable {K G V : Type*} [Field K] [DecidableEq K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : LinearRight K G V) (a : Coordinates K V) (s : List G) (rs : List V)

theorem reduceRows_iff (v : V) : reduceRows rs a.tests v = 0 ↔ v ∈ rowSpan K rs := by
  constructor
  · intro h
    simpa only [h, sub_zero] using sub_reduceRows rs a.tests v
  · exact fun h => reduceRows_zero rs a.tests (fun z _ => a.separates z) h

def testFixed (g : G) : V →ₗ[K] V :=
  (reduceRows rs a.tests).comp (ρ.act g - LinearMap.id)

def fixedTests : List (V → K) :=
  s.flatMap fun g => a.tests.map fun (c : V →ₗ[K] K) => ⇑(c.comp (testFixed ρ a rs g))

def fixedRows : List V := kernelRows a.gens (fixedTests ρ a s rs)

theorem fixedTests_length : (fixedTests ρ a s rs).length = s.length * a.tests.length := by
  induction s with
  | nil => simp [fixedTests]
  | cons g s ih =>
    rw [fixedTests] at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem fixedRows_length : (fixedRows ρ a s rs).length = a.gens.length :=
  kernelRows_length _ _

theorem fixedRows_correct (v : V) :
    v ∈ rowSpan K (fixedRows ρ a s rs) ↔ ∀ g ∈ s, ρ.act g v - v ∈ rowSpan K rs := by
  have h (f : V → K) (hf : f ∈ fixedTests ρ a s rs) : LinearOnSpace ⊤ f := by
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hf
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hg
    exact linearOnSpace_of_linearMap _ _
  rw [fixedRows, kernelRows_correct h le_top, a.spans]
  constructor
  · rintro ⟨_,hv⟩ g hg
    apply (reduceRows_iff a rs _).mp
    apply a.separates
    intro c hc
    exact hv _ (List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)
  · intro hv
    refine ⟨Submodule.mem_top, ?_⟩
    intro f hf
    obtain ⟨g,hg,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact (congrArg c ((reduceRows_iff a rs _).mpr (hv g hg))).trans (map_zero c)

variable [DecidableEq V]

def nextRow : V :=
  ((fixedRows ρ a s rs).find? fun v => decide (reduceRows rs a.tests v ≠ 0)).getD 0

theorem nextRow_correct (hv : ∃ v ∉ rowSpan K rs, ∀ g ∈ s, ρ.act g v - v ∈ rowSpan K rs) :
    let v := nextRow ρ a s rs
    v ∉ rowSpan K rs ∧ ∀ g ∈ s, ρ.act g v - v ∈ rowSpan K rs := by
  unfold nextRow
  cases he : (fixedRows ρ a s rs).find? (fun v => decide (reduceRows rs a.tests v ≠ 0)) with
  | none =>
    have hle : rowSpan K (fixedRows ρ a s rs) ≤ rowSpan K rs := by
      apply Submodule.span_le.mpr
      intro z hz
      apply (reduceRows_iff a rs _).mp
      exact of_not_not (fun h => List.find?_eq_none.mp he z hz (decide_eq_true h))
    obtain ⟨v,hv,hf⟩ := hv
    exact (hv (hle ((fixedRows_correct ρ a s rs v).mpr hf))).elim
  | some v =>
    have h := List.find?_some he
    rw [decide_eq_true_eq, Ne, reduceRows_iff] at h
    exact ⟨h, (fixedRows_correct ρ a s rs v).mp (row_mem (List.mem_of_find?_eq_some he))⟩

end GI.FiniteAlgebra.Transport
