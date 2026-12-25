module

public import GITheory.Auxiliary.SingleExponential.Coloring.Lift

@[expose] public section

/-!
# Orbit comparison on a single primitive block

If the larger group contains the alternating group, ordered pairs force
double transitivity of the smaller group. A distinguishing paint for
that subgroup fixes all its elements, so a further singleton test detects
every residual motion of the larger group.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Primitive

variable {X : Type*} [Fintype X] [DecidableEq X] {J K : Subgroup (Perm X)} {b : ℕ}

def Simulates (J K : Subgroup (Perm X)) (b : ℕ) : Prop :=
  ∀ c : Paint X, cost c ≤ b → ∀ g ∈ J, ∃ k ∈ K, k⁻¹*g ∈ oriented c

theorem Simulates.mono (h : Simulates J K b) {a : ℕ} (hle : a ≤ b) : Simulates J K a :=
  fun c hc => h c (hc.trans hle)

theorem fix_one {g : Perm X} {x : X} (h : g ∈ oriented (binary {x})) : g x = x :=
  Finset.mem_singleton.mp ((binary_stable h x).mpr (Finset.mem_singleton_self _))

theorem Simulates.pair (h : Simulates J K b) (hb : 4*Fintype.card X ≤ b)
    {g : Perm X} (hg : g ∈ J) (x y : X) : ∃ k ∈ K, k x = g x ∧ k y = g y := by
  obtain ⟨k,hk,hs⟩ := h (blend (binary {x}) (binary {y})) (by
    rw [blend_cost,binary_cost,binary_cost]
    omega) g hg
  obtain ⟨hx,hy⟩ := blend_le _ _ hs
  have ex : k.symm (g x) = x := fix_one hx
  have ey : k.symm (g y) = y := fix_one hy
  exact ⟨k,hk,(k.symm_apply_eq.mp ex).symm,(k.symm_apply_eq.mp ey).symm⟩

theorem Simulates.double (h : Simulates J K b) (hb : 4*Fintype.card X ≤ b)
    (hs : 4 ≤ Nat.card X) (ha : alternatingGroup X ≤ J) : Double K := by
  have := alternatingGroup.isMultiplyPretransitive X
  have hd : MulAction.IsMultiplyPretransitive (alternatingGroup X) X 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card X - 2) (by omega) (Nat.sub_le _ _)
  intro x y u v hxy huv
  obtain ⟨g,hx,hy⟩ := MulAction.is_two_pretransitive_iff.mp hd hxy huv
  obtain ⟨k,hk,h1,h2⟩ := h.pair hb (ha g.property) x y
  exact ⟨⟨k,hk⟩,h1.trans hx,h2.trans hy⟩

omit [Fintype X] [DecidableEq X] in
theorem primitive_of_double [Nontrivial X] (h : Double K) : (action K).Primitive := by
  refine ⟨?_,inferInstance,?_⟩
  · intro x y
    obtain ⟨u,hu⟩ := exists_ne x
    obtain ⟨v,hv⟩ := exists_ne y
    obtain ⟨k,hk,_⟩ := h hu.symm hv.symm
    exact ⟨k⁻¹,(show k.val.symm.symm x = y from hk)⟩
  intro r hr
  by_cases he : ∀ x y, r x y → x = y
  · left
    exact Setoid.ext fun x y => ⟨he x y,fun e => by
      change x = y at e
      subst y
      exact r.refl x⟩
  push Not at he
  obtain ⟨x,y,hrxy,hxy⟩ := he
  right
  apply Setoid.eq_top_iff.mpr
  intro u v
  by_cases huv : u = v
  · subst v
    exact r.refl _
  obtain ⟨k,hx,hy⟩ := h hxy huv
  rw [← hx,← hy]
  exact hr hrxy k⁻¹

theorem Simulates.rigid (h : Simulates J K b) (hle : K ≤ J)
    (c : Paint X) (hb : 2*cost c + 2*Fintype.card X ≤ b)
    (hd : Distinguishing K c) : J ≤ K := by
  intro g hg
  obtain ⟨k,hk,hs⟩ := h c (by omega) g hg
  have he : k⁻¹ * g = 1 := by
    apply Perm.ext
    intro x
    obtain ⟨u,hu,hv⟩ := h (blend c (binary {x})) (by rw [blend_cost,binary_cost]; omega)
      (k⁻¹*g) (J.mul_mem (J.inv_mem (hle hk)) hg)
    obtain ⟨hm,hx⟩ := blend_le _ _ hv
    have hfix : u⁻¹ ∈ oriented c := by
      simpa only [mul_inv_cancel_right] using (oriented c).mul_mem hm ((oriented c).inv_mem hs)
    have := hd _ (K.inv_mem hu) (preserves hfix)
    rw [this,one_mul] at hx
    exact fix_one hx
  rwa [← inv_mul_eq_one.mp he]

theorem Simulates.alternating (h : Simulates J K b) (hle : K ≤ J)
    (hb : 198*Fintype.card X ≤ b) (hs : 4 ≤ Nat.card X)
    (ha : alternatingGroup X ≤ J) : alternatingGroup X ≤ K := by
  by_contra hn
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hp := primitive_of_double (h.double (by omega) hs ha)
  obtain ⟨c,hc,hd⟩ := primitive hp (fun e => hn e.2)
  exact hn (ha.trans (h.rigid hle c (by omega) hd))

end GI.Auxiliary.SingleExponential.Coloring
