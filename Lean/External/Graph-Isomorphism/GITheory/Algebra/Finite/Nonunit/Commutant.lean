module

public import GITheory.Algebra.Finite.Nonunit.Cyclic
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# A commutant test for irreducibility

When the radical vanishes, the image algebra is semisimple. Every
invariant subspace admits an image-algebra projection. A field
commutant rules out all nontrivial projections. The alternative
nonzero nonunit supplies a proper invariant kernel.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable {n : ℕ} (b : Basis (Fin n) F ρ.operators)

noncomputable def commutant := Subalgebra.centralizer F (Set.range (fun i => (b i).val))

theorem commutant_commutes (x : ρ.commutant b) (a : ρ.operators) :
    a.val * x.val = x.val * a.val := by
  have h : (LinearMap.mulRight F x.val).comp ρ.operators.val.toLinearMap =
      (LinearMap.mulLeft F x.val).comp ρ.operators.val.toLinearMap := by
    apply b.ext
    intro i
    exact (Subalgebra.mem_centralizer_iff _).mp x.property _ (Set.mem_range_self i)
  exact LinearMap.congr_fun h a

theorem kernel_stable (x : ρ.commutant b) : ρ.Stable x.val.ker := by
  have h (g : G) : ρ.subspaces.act x.val.ker g ≤ x.val.ker := by
    rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (x.val * ρ.act g) v = 0
    have he : ρ.act g * x.val = x.val * ρ.act g :=
      ρ.commutant_commutes b x ⟨_,ρ.act_mem g⟩
    rw [← he,mul_apply_eq_comp,LinearMap.mem_ker.mp hv,map_zero]
  intro g
  apply le_antisymm (h g)
  have hh : ρ.subspaces.act (ρ.subspaces.act x.val.ker g⁻¹) g ≤
      ρ.subspaces.act x.val.ker g := Submodule.map_mono (h g⁻¹)
  rwa [RightAction.inv_act] at hh

def operatorSubspace (U : Submodule F V) (hu : ∀ g, U.map (ρ.act g) ≤ U) :
    Submodule ρ.operators V where
  carrier := U
  add_mem' := U.add_mem
  zero_mem' := U.zero_mem
  smul_mem' a v hv := ρ.invariant_operators U hu _ a.property ⟨v,hv,rfl⟩

def inCommutant (T : End ρ.operators V) : ρ.commutant b :=
  ⟨T.restrictScalars F,(Subalgebra.mem_centralizer_iff _).mpr (by
    rintro _ ⟨i,rfl⟩
    exact LinearMap.ext (fun v => (map_smul T (b i) v).symm))⟩

theorem simple_of_commutant [IsArtinianRing ρ.operators]
    (hr : Ring.jacobson ρ.operators = ⊥) (hc : IsField (ρ.commutant b)) : ρ.Simple := by
  have := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hr
  intro U hu
  let W := ρ.operatorSubspace U hu
  obtain ⟨D,hd⟩ := exists_isCompl W
  let x := ρ.inCommutant b (W.projection D hd)
  by_cases h : x = 0
  · left
    apply bot_unique
    intro v hv
    have hz : W.projection D hd v = 0 := congrArg (fun T : ρ.commutant b => T.val v) h
    exact (Submodule.projection_apply_left hd ⟨v,hv⟩).symm.trans hz
  · right
    obtain ⟨y,hy⟩ := hc.mul_inv_cancel h
    apply top_unique
    intro v _
    have hz : W.projection D hd (y.val v) = v := congrArg (fun T : ρ.commutant b => T.val v) hy
    exact hz ▸ Submodule.projection_apply_mem hd (y.val v)

end GI.FiniteAlgebra.LinearRight
