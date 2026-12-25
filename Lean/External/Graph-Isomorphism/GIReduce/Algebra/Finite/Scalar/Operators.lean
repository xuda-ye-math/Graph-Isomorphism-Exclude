module

public import GIReduce.Algebra.Finite.Scalar.Closure
public import GITheory.Algebra.Finite.Scalar.Algebra
public import GITheory.Group.Cover

@[expose] public section

/-!
# Computing the operator algebra

The list starts at the identity. At each step multiply on the left by
the action of a generator or its inverse, append to the current rows,
then reduce. The probes evaluate operators on the supplied vectors and
apply the supplied linear forms. No group enumeration is involved.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (s : List G) (a : Coordinates F V)

def element (g : G) : ρ.operators := ⟨ρ.act g,ρ.act_mem g⟩

theorem element_mul (g h : G) : ρ.element (g*h) = ρ.element h * ρ.element g :=
  Subtype.ext (ρ.act_mul_op g h)

def opTests : List (ρ.operators →ₗ[F] F) :=
  (a.gens ×ˢ a.tests).map fun p => p.2.comp (ρ.evaluate p.1)

theorem opTests_length : (ρ.opTests a).length = a.gens.length * a.tests.length := by
  simp [opTests,List.length_product]

theorem opTests_exact (T : ρ.operators) (h : ∀ c ∈ ρ.opTests a, c T = 0) : T = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  apply a.zero_of_gens T.val
  intro v hv
  apply a.separates
  intro c hc
  exact h _ (List.mem_map.mpr ⟨(v,c),List.mem_product.mpr ⟨hv,hc⟩,rfl⟩)

def opMoves : List (End F ρ.operators) :=
  (s ++ s.map Inv.inv).map fun g => LinearMap.mulLeft F (ρ.element g)

theorem opMoves_length : (ρ.opMoves s).length = s.length + s.length := by simp [opMoves]

theorem opMoves_full (hs : listGroup s = ⊤) (U : Submodule F ρ.operators)
    (hu : 1 ∈ U) (ht : ∀ T ∈ ρ.opMoves s, U.map T ≤ U) : U = ⊤ := by
  have hm (g : G) (hg : g ∈ s ++ s.map Inv.inv) (x : ρ.operators) (hx : x ∈ U) :
      ρ.element g * x ∈ U :=
    ht _ (List.mem_map.mpr ⟨g,hg,rfl⟩) ⟨x,hx,rfl⟩
  have he (g : G) : ∀ x ∈ U, ρ.element g * x ∈ U := by
    have hg : g ∈ Subgroup.closure {y | y ∈ s} := by
      change g ∈ listGroup s
      rw [hs]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction_right with
    | one => simp [show ρ.element 1 = 1 from Subtype.ext ρ.act_one_op]
    | mul_right k _ b hb ih =>
      intro x hx
      rw [element_mul,mul_assoc]
      exact hm b (List.mem_append_left _ hb) _ (ih x hx)
    | mul_inv_cancel k _ b hb ih =>
      intro x hx
      rw [element_mul,mul_assoc]
      exact hm _ (List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩)) _ (ih x hx)
  have ha (T : End F V) (hT : T ∈ Algebra.adjoin F (Set.range ρ.act)) :
      ∀ x ∈ U, (⟨T,hT⟩ : ρ.operators) * x ∈ U := by
    induction hT using Algebra.adjoin_induction with
    | mem T h => obtain ⟨g,rfl⟩ := h; exact he g
    | algebraMap r =>
      intro x hx
      change algebraMap F ρ.operators r * x ∈ U
      rw [← Algebra.smul_def]
      exact U.smul_mem r hx
    | add T W hT hW ih jh =>
      intro x hx
      change ((⟨T,hT⟩ : ρ.operators) + ⟨W,hW⟩) * x ∈ U
      rw [add_mul]
      exact U.add_mem (ih _ hx) (jh _ hx)
    | mul T W hT hW ih jh =>
      intro x hx
      change (⟨T,hT⟩ : ρ.operators) * ⟨W,hW⟩ * x ∈ U
      rw [mul_assoc]
      exact ih _ (jh _ hx)
  apply top_unique
  intro T _
  exact (mul_one T) ▸ ha T.val T.property 1 hu

variable [DecidableEq F] [FiniteDimensional F V]

def opCoordinates (hs : listGroup s = ⊤) : Coordinates F ρ.operators where
  gens := saturate (ρ.opTests a) (ρ.opMoves s) [1] (ρ.opTests a).length
  tests := ρ.opTests a
  spans := ρ.opMoves_full s hs _
    ((saturate_contains _ _ _ (ρ.opTests_exact a) _) (row_mem List.mem_cons_self))
    (saturate_stable _ _ _ (ρ.opTests_exact a))
  separates := ρ.opTests_exact a

theorem opCoordinates_length (hs : listGroup s = ⊤) :
    (ρ.opCoordinates s a hs).gens.length ≤ a.gens.length * a.tests.length + 1 ∧
    (ρ.opCoordinates s a hs).tests.length = a.gens.length * a.tests.length := by
  refine ⟨?_,ρ.opTests_length a⟩
  change (saturate _ _ _ (ρ.opTests a).length).length ≤ _
  rw [← ρ.opTests_length a]
  cases h : (ρ.opTests a).length with
  | zero => exact le_rfl
  | succ n =>
    have he := saturate_length (ρ.opTests a) (ρ.opMoves s) [1] n
    rw [h] at he
    exact Nat.le_succ_of_le he

end GI.FiniteAlgebra.LinearRight
