module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Chart

@[expose] public section

/-!
# Finite validation of a candidate transporter

Check inclusions of annihilators on the computed kernel rows. A
representative and the generators suffice for a projective coset.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

def containsRows (N : Frame.{0,0} p P d) (v u : N.V) : Prop :=
  ∀ T ∈ N.annRows v, N.action.evaluate u T = 0

instance containsRowsTest (N : Frame.{0,0} p P d) (v u : N.V) :
    Decidable (containsRows N v u) := by
  letI := N.coords.decEq
  unfold containsRows
  infer_instance

theorem containsRows_iff (v u : N.V) :
    containsRows N v u ↔ N.action.annihilator v ≤ N.action.annihilator u := by
  rw [← N.annRows_spec v,rowSpan,Submodule.span_le]
  exact ⟨fun h T ht => (N.action.mem_annihilator u T).mpr (h T ht),
    fun h T ht => (N.action.mem_annihilator u T).mp (h ht)⟩

def equalRows (N : Frame.{0,0} p P d) (v u : N.V) : Prop :=
  containsRows N v u ∧ containsRows N u v

instance equalRowsTest (N : Frame.{0,0} p P d) (v u : N.V) :
    Decidable (equalRows N v u) := by
  unfold equalRows
  infer_instance

theorem equalRows_iff (v u : N.V) :
    equalRows N v u ↔ N.action.annihilator v = N.action.annihilator u := by
  rw [equalRows,containsRows_iff,containsRows_iff,le_antisymm_iff]

variable (x : N.VectorPair) (b : GeneratorCoset N.G)

def Valid : Prop :=
  equalRows N (N.action.act b.rep⁻¹ x.target) x.source ∧
    ∀ g ∈ b.generators, equalRows N (N.action.act g x.source) x.source

instance validTest : Decidable (Valid x b) := by
  unfold Valid
  infer_instance

theorem valid_of_subset (h : b.solutions ⊆ N.projectiveSet x.source x.target) :
    Valid x b := by
  have hr := (N.action.adjoint.subspaces.act_eq_iff _ _ _).mp (h (mem_rightSet_self _ _))
  refine ⟨(equalRows_iff _ _).mpr ?_,fun g hg => (equalRows_iff _ _).mpr ?_⟩
  · rw [← N.action.move_annihilator]
    exact hr
  have he : g*b.rep ∈ N.projectiveSet x.source x.target :=
    h ((mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hg))
  rw [← N.action.move_annihilator]
  refine Eq.trans ?_ hr
  symm
  apply (N.action.adjoint.subspaces.act_eq_iff _ _ _).mp
  rw [← RightAction.act_mul]
  exact he

theorem stable (h : Valid x b) (g : N.G) (hg : g ∈ listGroup b.generators) :
    N.action.annihilator (N.action.act g x.source) = N.action.annihilator x.source := by
  have he : listGroup b.generators ≤
      N.action.adjoint.subspaces.stabilizer (N.action.annihilator x.source) := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    apply (RightAction.mem_stabilizer _ _ _).mpr
    rw [N.action.move_annihilator]
    exact (equalRows_iff _ _).mp (h.2 a ha)
  rw [← N.action.move_annihilator]
  exact he hg

end GI.Vector.Affine.Frame.Coordinate
