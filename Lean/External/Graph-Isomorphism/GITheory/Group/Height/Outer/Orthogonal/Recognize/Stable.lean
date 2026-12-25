module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Kernel

@[expose] public section

/-!
# Equivariance of singular flags and their unipotent kernels
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {A B C : Submodule F V}

variable {G : Subgroup (V ≃ₗ[F] V)} {D : Submodule F V} {P M : Subgroup G}

def Respects (Q : QuadraticForm F V) (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  ∀ (g : G) (x : V), Q (g.val x) = Q x

def Stable (P : Subgroup G) (D : Submodule F V) : Prop :=
  ∀ g ∈ P, ∀ x ∈ D, g.val x ∈ D

theorem Respects.pair (h : Respects Q G) (g : G) (x y : V) :
    polar Q (g.val x) (g.val y) = polar Q x y := by
  simp only [polar,← map_add,h g]

theorem Stable.perpendicular (hs : Stable P D) (h : Respects Q G) : Stable P (perp Q D) := by
  intro g hg x hx
  apply mem_perp.mpr
  intro y hy
  have hm : g.val.symm y ∈ D := hs g⁻¹ (P.inv_mem hg) y hy
  have he := h.pair g (g.val.symm y) x
  rwa [g.val.apply_symm_apply,mem_perp.mp hx _ hm] at he

theorem Stable.normalizes (hs : Stable P D) (h : Respects Q G) :
    P ≤ Subgroup.normalizer (flag G Q D : Set G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg a ha
  have hl : Lowers Q D a := ha
  have he (x : V) :
      (g*a*g⁻¹).val x - x = g.val (a.val (g.val.symm x) - g.val.symm x) := by
    rw [map_sub,g.val.apply_symm_apply]
    rfl
  have hp := hs.perpendicular h
  change Lowers Q D _
  refine ⟨fun x hx => sub_eq_zero.mp ?_,fun x hx => ?_,fun x => ?_⟩
  · rw [he,hl.fixed (g.val.symm x) (hs g⁻¹ (P.inv_mem hg) x hx),sub_self,map_zero]
  · rw [he]
    exact hs g hg _ (hl.lower _ (hp g⁻¹ (P.inv_mem hg) x hx))
  rw [he]
  exact hp g hg _ (hl.upper _)

def fixedSpace (M : Subgroup G) : Submodule F V where
  carrier := {x | ∀ g ∈ M, g.val x = x}
  zero_mem' := fun g _ => map_zero g.val
  add_mem' := fun {x y} hx hy g hg => by rw [map_add,hx g hg,hy g hg]
  smul_mem' := fun c x hx g hg => by rw [map_smul,hx g hg]

theorem stable_fixed (h : P ≤ Subgroup.normalizer (M : Set G)) :
    Stable P (fixedSpace M) := by
  intro g hg x hx a ha
  have hm := (Subgroup.mem_set_normalizer_iff''.mp (h hg) a).mp ha
  have he := congrArg g.val (hx (g⁻¹ * a * g) hm)
  change g.val (g.val.symm (a.val (g.val x))) = _ at he
  rwa [g.val.apply_symm_apply] at he

/-- Singular part of the radical of the fixed space. -/
def singular (Q : QuadraticForm F V) (D : Submodule F V) : Submodule F V where
  carrier := {x | x ∈ D ∧ x ∈ perp Q D ∧ Q x = 0}
  zero_mem' := ⟨D.zero_mem,(perp Q D).zero_mem,map_zero Q⟩
  add_mem' := fun {x y} hx hy =>
    ⟨D.add_mem hx.1 hy.1,(perp Q D).add_mem hx.2.1 hy.2.1,
      by rw [QuadraticMap.map_add Q,hx.2.2,hy.2.2,mem_perp.mp hy.2.1 x hx.1,zero_add,zero_add]⟩
  smul_mem' := fun c x hx =>
    ⟨D.smul_mem c hx.1,(perp Q D).smul_mem c hx.2.1,by rw [QuadraticMap.map_smul Q,hx.2.2,smul_zero]⟩

theorem Stable.singular (hs : Stable P D) (h : Respects Q G) :
    Stable P (Recognize.singular Q D) :=
  fun g hg x hx => ⟨hs g hg x hx.1,hs.perpendicular h g hg x hx.2.1,(h g x).trans hx.2.2⟩

end GI.Height.OuterBudget.Quad.Recognize
