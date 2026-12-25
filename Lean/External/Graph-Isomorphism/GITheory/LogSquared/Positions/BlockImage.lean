module

public import GITheory.LogSquared.Positions.BlockSupport
public import GITheory.Group.Simple.BlockAction

@[expose] public section

/-!
# The two possible images of the permutation kernel on summands
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable {m : ℕ} (B : Linear.Blocks J m)
variable [IsSimpleGroup T] [Group.IsPerfect T] (p : J →* T)

theorem permutation_case (hp : Function.Surjective p) (hk : B.perm.ker ≤ p.ker)
    (hn : 2 ≤ n) : Sees p n := by
  have hk' : (RightAction.ofPerm B.perm).toPerm.ker ≤ p.ker := by
    rwa [RightAction.toPerm_ofPerm]
  obtain ⟨a,b,t,ht⟩ := Colors.two_subsets _ p hp hk'
  obtain ⟨x,hx⟩ := support B a
  obtain ⟨y,hy⟩ := support B b
  exact ⟨[x,y],hn,t,fun g hg => ht g ⟨hx g (hg x (by simp)),hy g (hg y (by simp))⟩⟩

theorem kernel_case (hfull : B.perm.ker.map p = ⊤) :
    ∃ i, Function.Surjective (p.comp (B.fixer i).subtype) ∧
      (B.restrict i).ker ≤ (p.comp (B.fixer i).subtype).ker := by
  let q := p.comp B.perm.ker.subtype
  have hq : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,hfull]
  have hk : (⨅ i ∈ (Set.univ : Set (Fin m)), (B.onKer i).ker) ≤ q.ker := by
    intro x hx
    rw [B.separates x (fun i =>
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) (Set.mem_univ _))]
    exact q.ker.one_mem
  obtain ⟨i,_,hi⟩ := Simple.factors_kernel q hq B.onKer Set.univ Set.finite_univ hk
  let K := B.perm.ker.subgroupOf (B.fixer i)
  let u := p.comp (B.fixer i).subtype
  let incl := Subgroup.inclusion (B.ker_le i)
  have hu : K.map u = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨x,rfl⟩ := hq t
    exact ⟨incl x,x.property,rfl⟩
  refine ⟨i,?_,Simple.kill_of_inf u _ K hu ?_⟩
  · intro t
    obtain ⟨x,rfl⟩ := hq t
    exact ⟨incl x,rfl⟩
  · intro x hx
    exact hi (show (⟨x.val,hx.2⟩ : B.perm.ker) ∈ (B.onKer i).ker from hx.1)

end Test

end GI.LogSquared.Positions
end

