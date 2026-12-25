module

public import GIReduce.LogSquared.Coordinates.Scalar
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Fixed

@[expose] public section

/-!
# One source stabilizer problem per reachable ordered pair
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine.Frame GI.FiniteAlgebra.Transport
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

namespace MatchTable

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)

variable (i j : Fin (Fintype.card A.I))

def mover :=
  (Sift.orbitReps A.numbered.labels i N.gens).find?
    (fun g => decide (A.numbered.labels.act i g = j))

theorem hits {g : N.G} (h : mover A i j = some g) : A.numbered.labels.act i g = j := by
  unfold mover at h
  have he := List.find?_some h
  exact of_decide_eq_true he

theorem empty (h : mover A i j = none) : table A x i j = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨z,hz,he⟩ := Sift.orbitReps_complete A.numbered.labels i N.gens
    (show g ∈ listGroup N.gens by rw [N.generated]; exact Subgroup.mem_top _)
  exact List.find?_eq_none.mp h z hz (decide_eq_true (he.trans hg.1))

def read (v : N.V) := A.numbered.q i (N.powerOver F v)

def fixed : Set (A.numbered.labels.stabilizer i) :=
  {g | (A.numbered.fixed i).act g (read A i x.source) = read A i x.target}

theorem fixed_iff (g : A.numbered.labels.stabilizer i) :
    g ∈ fixed A x i ↔
      A.numbered.q i ((N.actionOver F).act g.val (N.powerOver F x.source)) =
        read A i x.target := by
  change (A.numbered.fixed i).act g (A.numbered.q i _) = _ ↔ _
  rw [A.numbered.fixed_eq]

theorem moved {g : N.G} (h : A.numbered.labels.act i g = j)
    (v w : N.ExtendedFourth F) :
    A.numbered.q j ((N.actionOver F).act g v) = A.numbered.q j w ↔
      A.numbered.q i v = A.numbered.q i ((N.actionOver F).act g⁻¹ w) := by
  constructor
  · intro he
    have hp := A.numbered.equal ((A.numbered.labels.act_eq_iff _ _ _).mp h) he
    rwa [← LinearRight.act_mul,mul_inv_cancel,LinearRight.act_one] at hp
  intro he
  have hp := A.numbered.equal h he
  rwa [← LinearRight.act_mul,inv_mul_cancel,LinearRight.act_one] at hp

theorem fixed_image {g : N.G} (h : A.numbered.labels.act i g = j) :
    (fun z : A.numbered.labels.stabilizer i => z.val*g) ''
      fixed A (Coordinate.Chart.back x g) i = table A x i j := by
  ext k
  constructor
  · rintro ⟨z,hz,rfl⟩
    have he := (RightAction.mem_stabilizer _ _ _).mp z.property
    refine ⟨by rw [A.numbered.labels.act_mul,he,h],?_⟩
    rw [LinearRight.act_mul,moved A i j h,N.actionOver_power F g⁻¹]
    exact (fixed_iff _ _ _ _).mp hz
  intro hk
  have he : k*g⁻¹ ∈ A.numbered.labels.stabilizer i := by
    rw [RightAction.mem_stabilizer,A.numbered.labels.act_mul,hk.1,← h,A.numbered.labels.act_inv]
  refine ⟨⟨_,he⟩,(fixed_iff _ _ _ _).mpr ?_,inv_mul_cancel_right k g⟩
  change A.numbered.q i ((N.actionOver F).act (k*g⁻¹) (N.powerOver F x.source)) =
    A.numbered.q i (N.powerOver F (N.action.act g⁻¹ x.target))
  rw [← N.actionOver_power,← moved A i j h,← LinearRight.act_mul,inv_mul_cancel_right]
  exact hk.2

end MatchTable
end

end GI.LogSquared.Coordinates

