module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Engine

@[expose] public section

/-!
# Reducing any coordinate pair to a stabilizer

An explicit orbit traversal either proves the cell empty or supplies
a multiplier. After moving the target back, only the action of the
source label stabilizer on its own coordinate is needed.
-/

namespace GI.Vector.Affine.Frame.Coordinate.Chart

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (C : Chart N) (x : N.VectorPair) (i j : Fin C.count)

def mover :=
  (Sift.orbitReps C.labels i N.gens).find? fun g => decide (C.labels.act i g = j)

theorem mover_hits {g : N.G} (h : C.mover i j = some g) : C.labels.act i g = j :=
  by
    unfold mover at h
    have he := List.find?_some h
    exact of_decide_eq_true he

theorem mover_empty (h : C.mover i j = none) : C.entries x i j = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨z,hz,he⟩ := Sift.orbitReps_complete C.labels i N.gens
    (show g ∈ listGroup N.gens by rw [N.generated]; exact Subgroup.mem_top _)
  exact List.find?_eq_none.mp h z hz (decide_eq_true (he.trans hg.1))

def back (x : N.VectorPair) (g : N.G) : N.VectorPair where
  source := x.source
  target := N.action.act g⁻¹ x.target
  left := x.left
  right h := x.right ((N.action.bijective _).1 (h.trans (map_zero _).symm))

def fixed : Set (C.labels.stabilizer i) :=
  {g | C.read i (N.action.act g.val x.source) = C.read i x.target}

theorem read_iff {g : N.G} (h : C.labels.act i g = j) (v u : N.V) :
    C.read j (N.action.act g v) = C.read j u ↔
      C.read i v = C.read i (N.action.act g⁻¹ u) := by
  constructor
  · intro he
    have ht := C.transport j g⁻¹ _ _ he
    rw [(C.labels.act_eq_iff _ _ _).mp h,← N.action.act_mul,mul_inv_cancel,
      N.action.act_one] at ht
    exact ht
  intro he
  have ht := C.transport i g _ _ he
  rw [h,← N.action.act_mul,inv_mul_cancel,N.action.act_one] at ht
  exact ht

theorem fixed_image {g : N.G} (h : C.labels.act i g = j) :
    (fun z : C.labels.stabilizer i => z.val * g) '' C.fixed (back x g) i =
      C.entries x i j := by
  ext k
  constructor
  · rintro ⟨z,hz,rfl⟩
    have he := (RightAction.mem_stabilizer _ _ _).mp z.property
    refine ⟨by rw [C.labels.act_mul,he,h],?_⟩
    rw [N.action.act_mul,C.read_iff i j h]
    exact hz
  intro hk
  have he : k*g⁻¹ ∈ C.labels.stabilizer i := by
    rw [RightAction.mem_stabilizer,C.labels.act_mul,hk.1,← h,C.labels.act_inv]
  refine ⟨⟨_,he⟩,?_,inv_mul_cancel_right k g⟩
  change C.read i (N.action.act (k*g⁻¹) x.source) = C.read i (N.action.act g⁻¹ x.target)
  rw [← C.read_iff i j h,← N.action.act_mul,inv_mul_cancel_right]
  exact hk.2

end GI.Vector.Affine.Frame.Coordinate.Chart
