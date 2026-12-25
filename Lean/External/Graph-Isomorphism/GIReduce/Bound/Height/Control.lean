module

public import GIReduce.Bound.Height.Kernel
public import GITheory.Group.Height.Formula

@[expose] public section

/-!
# Testing the residual action on generators

The control condition forms a subgroup of the ambient finite group.
For a type I factor we test inner action. For a type II factor it
suffices to check that the supplied kernel generators stay in the
kernel. Both tests use the explicit simple permutation projection.
-/

namespace GI.Height.Compute

open Service Function Subgroup

variable {G T X : Type} [Group G] [Group T] {F : Subgroup G} [F.Normal]

def controlMonoid (p : F →* T) : Submonoid G where
  carrier := {g | Controls p g}
  one_mem' := Controls.of_mem _ F.one_mem
  mul_mem' := by
    intro a b ha hb
    change Controls p a at ha
    change Controls p b at hb
    constructor
    · intro x hx
      rw [map_mul,MulAut.mul_apply]
      exact ha.kernel _ (hb.kernel _ hx)
    intro h
    obtain ⟨t,ht⟩ := ha.inner h
    obtain ⟨u,hu⟩ := hb.inner h
    exact ⟨t*u,Extension.mul p ht hu⟩

def controller [Finite G] (p : F →* T) : Subgroup G where
  toSubmonoid := controlMonoid p
  inv_mem' := by
    intro g hg
    have he : g⁻¹ = g ^ (orderOf g - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
    rw [he]
    exact (controlMonoid p).pow_mem hg _

theorem controls_iff [Finite G] (p : F →* T) (s : List G) :
    (∀ g ∈ s, Controls p g) ↔ ∀ g ∈ listGroup s, Controls p g := by
  change _ ↔ listGroup s ≤ controller p
  rw [listGroup,closure_le]
  rfl

structure Fee (T : Type) [Group T] where
  cost : ℕ
  exact_cost : cost = price T
  innerTest : Bool
  exact_test : innerTest ↔ TypeI T

namespace Projection

variable {n : ℕ} (y : Projection F n) (f : Fee y.T)
    [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain F X) (s : List F)
    (hs : listGroup s = ⊤)

def check (g : G) : Bool :=
  if f.innerTest then (inner y.p (Extension.twist y.p g) s y.domain).isSome
  else (y.kernel D s).all fun x => decide (y.p (MulAut.conjNormal g x) = 1)

include hs in
theorem check_iff (g : G) : y.check f D s g ↔ Controls y.p g := by
  rw [check]
  split
  · rename_i h
    rw [inner_some _ _ _ _ hs y.onto]
    exact ⟨fun ⟨t,ht⟩ => Controls.of_inner t ht,fun hc => hc.inner (f.exact_test.mp h)⟩
  rename_i h
  simp only [List.all_eq_true,decide_eq_true_eq]
  have he : (∀ x ∈ y.kernel D s, y.p (MulAut.conjNormal g x) = 1) ↔
      y.p.ker ≤ (Extension.twist y.p g).ker := by
    conv_rhs => rw [← y.kernel_eq D s hs,listGroup,closure_le]
    rfl
  rw [he]
  exact ⟨fun hk => ⟨fun _ hx => hk hx,fun ht => (h (f.exact_test.mpr ht)).elim⟩,
    fun hc _ hx => hc.kernel _ hx⟩

def paid (r : ℕ → List G) (j : ℕ) :=
  decide (f.cost ≤ j+1) && (r (j+1-f.cost)).all (y.check f D s)

include hs in
theorem paid_iff [Finite G] (r : ℕ → List G) (j : ℕ)
    (hr : ∀ i ≤ j, listGroup (r i) = residual i G) :
    y.paid f D s r j ↔ Paid (j+1) y.p := by
  have hp : 0 < price y.T := price_pos _
  rw [paid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,f.exact_cost,Height.paid_iff]
  simp only [y.check_iff f D s hs]
  rw [controls_iff,hr _ (by omega)]

end Projection
end GI.Height.Compute
