module

public import GITheory.LogSquared.Positions.MoveLinear

@[expose] public section

/-!
# Aggregating arbitrary matrix positions with a solvable common kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace LayerCharge
open GI.FiniteAlgebra Module RankLayer
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    {K M : Subgroup G} {a b c d : ℕ}

theorem family {I : Type} (N : I → Subgroup G) [∀ i, (N i).Normal]
    (u v : I → ℕ) (h : ∀ i, LayerCharge (N i) (u i) (v i)) (s : Finset I) :
    LayerCharge (⨅ i ∈ s, N i) (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iInf_false,iInf_top]
    exact trivial
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have e : (⨅ j ∈ insert i s, N j) = N i ⊓ ⨅ j ∈ s, N j := by
      change (⨅ j ∈ ((insert i s : Finset I) : Set I), N j) = _
      rw [Finset.coe_insert,iInf_insert]
      rfl
    have : (⨅ j ∈ s, N j).Normal :=
      normal_iInf_normal (fun j => normal_iInf_normal (fun _ => inferInstance))
    rw [e]
    intro J _ T _ _ _ _ p hp he
    exact intersection (h i) ih p hp he

theorem kills [K.Normal] [Group.IsSolvable K] {T : Type} [Group T] [IsSimpleGroup T]
    [Group.IsPerfect T] (p : G →* T) (hp : Surjective p) : K ≤ p.ker := by
  rw [← Subgroup.map_eq_bot_iff]
  refine ((show (K.map p).Normal from Normal.map inferInstance _ hp).eq_bot_or_eq_top).resolve_right ?_
  intro he
  have hs : Surjective (p.comp K.subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,he]
  exact Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective hs)

end LayerCharge

namespace Named
open Movement Module
variable {I G : Type} [Group G] [Fintype I] (A : Named G I)

def kernel : Subgroup G := ⨅ i ∈ (Finset.univ : Finset I), (A.action i).vectors.toPerm.ker

instance kernel_normal : A.kernel.Normal :=
  normal_iInf_normal (fun _ => normal_iInf_normal (fun _ => inferInstance))

variable [∀ i, Finite (A.E i)] [Group.IsSolvable A.kernel]
    {J : Type} [Fintype J] {T : J → Type} [∀ j, Group (T j)] [∀ j, Finite (T j)]
    [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)]
    (p : G →* ∀ j, T j) (hp : Surjective p)
include hp

theorem index_charge (main : CFSG) :
    Fintype.card J ≤ RankLayer.exponent * ∑ i, finrank (A.E i) (A.V i) ∧
    ∑ j, axisBits T j ≤ LayerCharge.rate * ∑ i, A.width i := by
  have he : A.kernel ≤ p.ker :=
    le_ker fun j => LayerCharge.kills _ (coord_surjective hp j)
  rw [Finset.mul_sum,Finset.mul_sum]
  exact LayerCharge.family (fun i => (A.action i).vectors.toPerm.ker) _ _
    (fun i => LayerCharge.linear (A.action i) main) Finset.univ p hp he

omit [Fintype J] in
theorem axis_width (j : J) : ∃ i, axisBits T j ≤ A.width i := by
  have he : A.kernel ≤ (coord p j).ker := LayerCharge.kills _ (coord_surjective hp j)
  obtain ⟨i,_,hi⟩ := Simple.factors_kernel _ (coord_surjective hp j)
    (fun i => (A.action i).vectors.toPerm) (↑(Finset.univ : Finset I) : Set I)
    (Finset.finite_toSet _) he
  have : Finite (A.V i) := Module.finite_of_finite (A.E i)
  exact ⟨i,Nat.clog_le_of_le_pow ((RankThrough.degree _ _ (coord_surjective hp j) hi).trans
    (A.vector_size i))⟩

end Named

end GI.LogSquared.Positions
end

