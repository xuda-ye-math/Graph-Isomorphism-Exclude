module

public import GITheory.LogSquared.Positions.OrbitCentralizer

@[expose] public section

/-!
# A surviving kernel detects conjugation on one component
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
open GI.Linear
variable {E V I : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)}

namespace Pieces
variable (D : Pieces J I)

open Subgroup

theorem normal_join : (⨆ i, D.part i).Normal := by
  constructor
  intro x hx g
  let u := (MulAut.conj g).toMonoidHom
  have he : (⨆ i, D.part i) ≤ (⨆ i, D.part i).comap u := by
    apply iSup_le
    intro i y hy
    exact (le_iSup D.part (D.perm g i)) (D.move g i y hy)
  exact he hx

theorem fixes_part (i : I) : D.perm.ker ≤ normalizer (D.part i : Set J) := by
  apply le_normalizer_iff.mpr
  intro g hg x hx
  have he := D.move g i x hx
  rwa [MonoidHom.mem_ker.mp hg,Equiv.Perm.one_apply] at he

def component (i : I) : D.perm.ker →* MulAut (D.part i) :=
  (D.part i).normalizerMonoidHom.comp (Subgroup.inclusion (D.fixes_part i))

theorem component_kernel (i : I) (g : D.perm.ker) :
    g ∈ (D.component i).ker ↔ g.val ∈ centralizer (D.part i : Set J) := by
  change Subgroup.inclusion (D.fixes_part i) g ∈ (D.part i).normalizerMonoidHom.ker ↔ _
  rw [normalizerMonoidHom_ker]
  rfl

variable [Finite V] [Finite I] [Nonempty I] {T : Type} [Group T]
    [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}

theorem one_centralizer (c : Critical p) (h : D.perm.ker.map p = ⊤) :
    ∃ i, ∀ g ∈ D.perm.ker, g ∈ centralizer (D.part i : Set J) → p g = 1 := by
  let q := p.comp D.perm.ker.subtype
  have hq : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,h]
  have hk : (⨅ i ∈ (Set.univ : Set I), (D.component i).ker) ≤ q.ker := by
    intro g hg
    have hc (i : I) : g.val ∈ centralizer (D.part i : Set J) :=
      (D.component_kernel i g).mp (mem_iInf.mp (mem_iInf.mp hg i) (Set.mem_univ _))
    have hn : ¬ (⨆ i, D.part i) ≤ center J := by
      intro he
      let i := Classical.arbitrary I
      exact D.active i (le_centralizer_iff_isMulCommutative.mp
        (((le_iSup D.part i).trans he).trans (center_le_centralizer _)))
    have := D.normal_join
    apply c.center_ker
    apply c.centralizer_le _ hn
    have he : (⨆ i, D.part i) ≤ centralizer ({g.val} : Set J) := by
      apply iSup_le
      intro i a ha
      apply mem_centralizer_iff.mpr
      rintro _ rfl
      exact (mem_centralizer_iff.mp (hc i) a ha).symm
    exact mem_centralizer_iff.mpr fun a ha => (mem_centralizer_iff.mp (he ha) _ rfl).symm
  obtain ⟨i,_,hi⟩ := Simple.factors_kernel q hq D.component Set.univ Set.finite_univ hk
  exact ⟨i,fun g hg hc => hi ((D.component_kernel i ⟨g,hg⟩).mpr hc)⟩

end Pieces
end Test

end GI.LogSquared.Positions
end

