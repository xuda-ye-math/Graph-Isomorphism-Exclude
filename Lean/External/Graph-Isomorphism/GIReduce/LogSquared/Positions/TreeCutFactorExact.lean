module

public import GIReduce.LogSquared.Positions.TreeCutFactor

@[expose] public section

/-!
# The linear and translation parts agree on every fibre of the chosen projection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

open GI.Vector.Affine
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite K] [Finite V]
    (E : Equation F K V) (hs : E.linear.Simple) (hn : ¬ Principal E.linear E.delta)
    (desc : ∀ g ∈ E.linear.left.ker, E.delta g = 0)

omit [Finite K] [Finite V] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem fixed_on_fibre (i : I) (h : Silent E.linear E.delta (projection f i).ker)
    (g t : K) (he : (f g).1 i = (f t).1 i) :
    E.linear.act g = E.linear.act t ∧ E.delta g = E.delta t := by
  apply h.congr E.law
  have hk : t⁻¹ * g ∈ (projection f i).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show projection f i g = projection f i t from he,
      inv_mul_cancel]
  have hq : QuotientGroup.mk' (projection f i).ker (t⁻¹*g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hk
  rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hq

include hs hn desc in
theorem listed_image [Group.IsSolvable S] (hk : Group.IsSolvable f.ker)
    (l : List I) (hl : ∀ i, i ∈ l) :
    ∃ i ∈ l, ∀ g t : K, (f g).1 i = (f t).1 i →
      E.linear.act g = E.linear.act t ∧ E.delta g = E.delta t := by
  obtain ⟨u,hu,h⟩ := factor_coordinate E hs hn desc _ (joint_solvable f l hl hk)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  refine ⟨i,hi,fixed_on_fibre f E i ?_⟩
  rw [← read_ker]
  exact h

end Cut

end Mixed
end GI.LogSquared.Positions
end

