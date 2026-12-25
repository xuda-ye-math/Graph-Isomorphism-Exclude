module

public import GITheory.Vector.Affine.Central
public import GITheory.Table.Closure

@[expose] public section

/-!
# A compatible table on the component labels

The target congruence for an entry is taken modulo the fixed
space of its destination factor. The intersection of all these
spaces is zero. Each cell is an exact local affine fiber shifted
by any one representative moving the required label.
-/

namespace GI.Vector.Affine.System

open GI.FiniteAlgebra

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {M : Subgroup G} (S : System ρ f M I) (t : V)

def table : Table G I :=
  fun i j => {g | S.labels.act i g = j ∧ f g - t ∈ S.window j}

theorem table_matches (hm : NoFixed ρ M) : Matches S.labels (S.table t) = {g | f g = t} := by
  ext g
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply S.all_zero hm
    intro i
    have ht := (h (S.labels.act i g⁻¹)).2
    rwa [S.labels.inv_act] at ht
  · intro h i
    exact ⟨rfl,show f g - t ∈ S.window _ from by rw [show f g = t from h,sub_self]; exact Submodule.zero_mem _⟩

variable (hc : ρ.Cocycle f)

include hc in
theorem back (g h : G) : f (g*h⁻¹) = ρ.act h⁻¹ (f g - f h) := by
  have e := hc h h⁻¹
  rw [mul_inv_cancel,ρ.cocycle_one f hc,eq_comm,add_comm,add_eq_zero_iff_eq_neg] at e
  rw [hc,map_sub,e,sub_eq_add_neg]

include hc in
theorem compatible : Compatible S.labels (S.table t) where
  moves _ _ _ h := h.1
  ternary := by
    intro i i' j j' g h k hg hh hk
    refine ⟨S.labels.act_ternary hg.1 hh.1 hk.1,?_⟩
    have hu := (S.window j).sub_mem hg.2 hh.2
    rw [sub_sub_sub_cancel_right] at hu
    have hv := S.moves_window j h⁻¹ hu
    rw [← hh.1,S.labels.act_inv] at hv
    have hw := S.moves_window i' k hv
    rw [hk.1] at hw
    rw [hc,back hc,add_sub_assoc]
    exact (S.window j').add_mem hw hk.2

def wanted (i : I) (w : G) : S.Component i := (S.window i).mkQ (ρ.act w⁻¹ (t - f w))

include hc in
theorem shifted {i j : I} {w : G} (hw : S.labels.act i w = j) (g : S.localGroup i) :
    g.val * w ∈ S.table t i j ↔ S.localOffset i g = S.wanted t i w := by
  have h₁ : S.labels.act i (g.val*w) = j := by
    rw [S.labels.act_mul,S.mem_local.mp g.property,hw]
  change _ ∧ _ ↔ (S.window i).mkQ _ = (S.window i).mkQ _
  rw [and_iff_right h₁,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    hc,show ∀ a : V, a + f w - t = a - (t - f w) from fun _ => by abel]
  constructor
  · intro h
    have he := S.moves_window j w⁻¹ h
    rw [← hw,S.labels.act_inv,map_sub,← ρ.act_mul,mul_inv_cancel,ρ.act_one] at he
    exact he
  · intro h
    have he := S.moves_window i w h
    rw [hw,map_sub,← ρ.act_mul,inv_mul_cancel,ρ.act_one] at he
    exact he

end GI.Vector.Affine.System
