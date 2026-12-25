module

public import GITheory.LogSquared.Positions.MixedSparse

@[expose] public section

/-!
# An invariant spanning set supplies the visible permutation action
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra Module
variable {E V G : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (P : Set V) (h : ∀ g, ∀ v ∈ P, ρ.act g v ∈ P)

def points : RightAction G P where
  act v g := ⟨ρ.act g v,h g _ v.property⟩
  act_one v := Subtype.ext (ρ.act_one v)
  act_mul v g k := Subtype.ext (ρ.act_mul g k v)

theorem points_kernel (hs : Submodule.span E P = ⊤) :
    (points ρ P h).toPerm.ker ≤ ρ.vectors.toPerm.ker := by
  intro g hg
  apply (Test.ker_iff _ _).mpr
  intro x
  let q := ρ.act g - LinearMap.id
  have hq : Submodule.span E P ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    have he := DFunLike.congr_fun (MonoidHom.mem_ker.mp
      ((points ρ P h).toPerm.ker.inv_mem hg)) (⟨v,hv⟩ : P)
    rw [RightAction.toPerm_apply,inv_inv] at he
    exact congrArg Subtype.val he
  rw [hs] at hq
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hq (Submodule.mem_top : x ∈ (⊤ : Submodule E V))))

theorem points_size [Finite V] (hs : Submodule.span E P = ⊤) : finrank E V ≤ Nat.card P := by
  classical
  let _ := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card]
  exact finrank_le_of_span_eq_top (show Submodule.span E (Set.range ((↑) : P → V)) = ⊤ by rw [Subtype.range_coe,hs])

end Mixed

end GI.LogSquared.Positions
end

