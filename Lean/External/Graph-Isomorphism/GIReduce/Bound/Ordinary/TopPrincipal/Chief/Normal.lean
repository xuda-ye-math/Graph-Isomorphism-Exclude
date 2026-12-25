module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Basic
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Base
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitMatrix
public import GITheory.Vector.Affine.Principal.LayerDegree

@[expose] public section

/-!
# Matrix algebras attached to any scalar-center normal layer

The normal subgroup may be trivial or act only by scalars. In that case
the matrix degree is one. No selection or activity hypothesis is needed.
-/

namespace GI.Vector.Affine.Frame

open Module GI.FiniteAlgebra

section Laws

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (U : Subgroup G)

theorem normal_adjoin [U.Normal] (g : G) :
    (Algebra.adjoin F (Set.range fun u : U => ρ.act u.val)).map
      (LinearEquiv.conjAlgEquiv F (ρ.equiv g)).toAlgHom =
      Algebra.adjoin F (Set.range fun u : U => ρ.act u.val) := by
  have h : ρ.Normalizes (Algebra.adjoin F (Set.range fun u : U => ρ.act u.val)) := by
    apply ρ.normalizes_adjoin
    rintro a _ ⟨u,rfl⟩
    rw [ρ.onEnd_act]
    exact ⟨⟨_,Subgroup.Normal.conj_mem' inferInstance _ u.property a⟩,rfl⟩
  apply le_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact h g t ht
  · intro t ht
    exact ⟨_,h g⁻¹ t ht,ρ.onEnd.vectors.inv_act t g⟩

theorem adjoin_mono {U W : Subgroup G} (h : U ≤ W) :
    Algebra.adjoin F (Set.range fun u : U => ρ.act u.val) ≤
      Algebra.adjoin F (Set.range fun w : W => ρ.act w.val) := by
  apply Algebra.adjoin_le
  rintro _ ⟨u,rfl⟩
  exact Algebra.subset_adjoin ⟨⟨u,h u.property⟩,rfl⟩

theorem adjoin_trivial (h : U = ⊥) :
    Algebra.adjoin F (Set.range fun u : U => ρ.act u.val) = ⊥ := by
  apply bot_unique
  apply Algebra.adjoin_le
  rintro _ ⟨u,rfl⟩
  change ρ.act u.val ∈ (⊥ : Subalgebra F (End F V))
  rw [Subgroup.mem_bot.mp (h.le u.property),show ρ.act 1 = 1 from
    LinearMap.ext ρ.act_one]
  exact one_mem _

end Laws

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) (U : Subgroup N.G) [U.Normal]
    (hc : N.action.layerCenter U = N.action.intertwiners ⊤)

include hs hn hc

theorem normal_simple : IsSimpleRing (N.action.layerAlgebra U) := by
  have := N.dimension_pos_iff.mp hn
  have he := N.commutant_field hs hn
  have := N.action.normal_semisimple he hs U
  exact N.action.layer_simple he U hc

theorem normal_matrix :
    ∃ (n : ℕ) (f : Matrix (Fin n) (Fin n) N.powerBase.K →ₐ[N.powerBase.K]
        End N.powerBase.K N.V),
      NeZero n ∧ n ^ 2 = N.action.slotDegree U ∧ Function.Injective f ∧
      f.range = Algebra.adjoin N.powerBase.K
        (Set.range fun u : U => N.powerBase.representation.act u.val) := by
  have he := N.commutant_field hs hn
  rw [N.powerBase_eq he]
  let _ := he.toField
  let K := N.action.intertwiners ⊤
  let _ := N.action.overField U he
  have := N.dimension_pos_iff.mp hn
  have := N.normal_simple hs hn U hc
  have := N.action.overField_central U he hc
  have : Finite (End (ZMod p) N.V) := Finite.of_injective
    (fun T : End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  have : Module.Finite K (N.action.layerAlgebra U) := Module.Finite.of_finite
  obtain ⟨n,hne,hd,⟨e⟩⟩ := SlotMatrix.matrix K (N.action.layerAlgebra U)
  let ι : N.action.layerAlgebra U →ₐ[K] End K N.V := {
    toFun a := {
      toFun := a.val
      map_add' := map_add _
      map_smul' c v := LinearMap.congr_fun
        (((N.action.layer_center_iff _ _).mp
          (N.action.layer_center_contains U he c.property)).2 _ a.property) v }
    map_zero' := LinearMap.ext fun _ => rfl
    map_add' _ _ := LinearMap.ext fun _ => rfl
    map_one' := LinearMap.ext fun _ => rfl
    map_mul' _ _ := LinearMap.ext fun _ => rfl
    commutes' _ := LinearMap.ext fun _ => rfl }
  let x : U → End K N.V := fun u => (N.centralBase he).representation.act u.val
  let C := Algebra.adjoin K (Set.range x)
  have hC (a : N.action.layerAlgebra U) : ι a ∈ C := by
    refine Algebra.adjoin_induction (p := fun t ht => ι ⟨t,ht⟩ ∈ C) ?_ ?_ ?_ ?_ a.property
    · rintro t (ht | ⟨u,rfl⟩)
      · exact C.algebraMap_mem (⟨t,ht⟩ : K)
      · exact Algebra.subset_adjoin (Set.mem_range_self (f := x) u)
    · intro r
      exact C.algebraMap_mem (algebraMap (ZMod p) K r)
    · intro a b ha hb h₁ h₂
      exact C.add_mem h₁ h₂
    · intro a b ha hb h₁ h₂
      exact C.mul_mem h₁ h₂
  let f := ι.comp e.symm.toAlgHom
  have heq := hd.trans (N.action.slotDegree_eq U he).symm
  refine ⟨n,f,hne,heq,f.toRingHom.injective,le_antisymm ?_ ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact hC (e.symm m)
  · apply Algebra.adjoin_le
    rintro _ ⟨u,rfl⟩
    let a : N.action.layerAlgebra U := ⟨_,N.action.layer_mem u.property⟩
    refine ⟨e a,?_⟩
    change ι (e.symm (e a)) = _
    rw [e.symm_apply_apply]
    rfl

end GI.Vector.Affine.Frame
