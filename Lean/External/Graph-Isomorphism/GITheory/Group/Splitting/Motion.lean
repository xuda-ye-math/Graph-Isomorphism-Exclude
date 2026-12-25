module

public import GITheory.Group.Splitting.Commutator
public import GITheory.Group.Splitting.Uniform

@[expose] public section

/-!
# Averaging conjugate intersections over a point stabilizer

Fix one moved point x. Conjugate the permutation by an element fixing x.
If the conjugate fixes the image of x, their commutator is nonidentity.
Otherwise charge one exceptional image. Double transitivity makes every
other letter uniform under this choice of conjugator.
-/

namespace GI.Splitting

open Equiv Primitive
open scoped commutatorElement

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

def fix (H : Subgroup (Perm X)) (x : X) := MulAction.stabilizer H x

def move {x : X} (y : X) (g : fix H x) : X := g.val.val y

omit [Fintype X] [DecidableEq X] in
theorem fixes {x : X} (g : fix H x) : g.val.val x = x := g.property

theorem moves_uniform (hd : Double H) {x y : X} (hy : y ≠ x) :
    Uniform (move (H := H) (x := x) y) (Finset.univ.erase x) := by
  constructor
  · intro g
    apply Finset.mem_erase.mpr
    exact ⟨fun h => hy (g.val.val.injective (h.trans (fixes g).symm)),Finset.mem_univ _⟩
  · intro a ha b hb
    obtain ⟨k,hk,hb'⟩ := hd (Finset.mem_erase.mp ha).1.symm (Finset.mem_erase.mp hb).1.symm
    refine ⟨Equiv.mulLeft (⟨k,hk⟩ : fix H x),fun g => ?_⟩
    change g.val.val y = a ↔ k.val (g.val.val y) = b
    rw [← hb',k.val.injective.eq_iff]

theorem support_conj_iff (a g : Perm X) (y : X) :
    y ∈ (g⁻¹ * a * g).support ↔ g y ∈ a.support := by
  rw [Perm.mem_support,Perm.mem_support,Perm.mul_apply,Perm.mul_apply,
    Ne,Perm.inv_eq_iff_eq]

theorem charge {a : Perm X} (ha : a ∈ H) {x : X} (hx : x ∈ a.support)
    (hm : ∀ b ∈ H, b ≠ 1 → a.support.card ≤ b.support.card)
    (g : fix H x) :
    let A := a.support.erase x
    let m := a.support.card
    m ≤ 3 + 3 * (∑ y ∈ A, if move y g ∈ A then 1 else 0) +
      m * (if move (a x) g ∈ A then 1 else 0) := by
  let A := a.support.erase x
  let m := a.support.card
  let b := g.val.val⁻¹ * a * g.val.val
  have hb : b ∈ H := H.mul_mem (H.mul_mem (H.inv_mem g.val.property) ha) g.val.property
  have hfix : x ∈ b.support := (support_conj_iff a _ x).mpr (by rw [fixes]; exact hx)
  have he (y : X) (hy : y ≠ x) : y ∈ b.support ↔ move y g ∈ A := by
    rw [support_conj_iff, Finset.mem_erase]
    exact (and_iff_right (show move y g ≠ x from
      fun h => hy (g.val.val.injective (h.trans (fixes g).symm)))).symm
  by_cases hu : a x ∈ b.support
  · have hu' := (he _ (Perm.mem_support.mp hx)).mp hu
    simp only [show move (a x) g ∈ a.support.erase x from hu',ite_true,mul_one]
    omega
  have hn : ⁅a,b⁆ ≠ 1 := by
    intro e
    have h := DFunLike.congr_fun (commutatorElement_eq_one_iff_mul_comm.mp e) x
    change a (b x) = b (a x) at h
    rw [Perm.notMem_support.mp hu] at h
    exact Perm.mem_support.mp hfix (a.injective h)
  have hk : ⁅a,b⁆ ∈ H := Subgroup.commutator_mem_commutator ha hb
    |> Subgroup.commutator_le_self H
  have hr := (hm _ hk hn).trans (support_bracket a b)
  have hI : (a.support ∩ b.support).erase x = A.filter fun y => move y g ∈ A := by
    ext y
    by_cases hy : y = x
    · simp [hy,A]
    · simp [A,hy,he y hy]
  have hc := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx,hfix⟩)
  rw [hI,Finset.card_filter] at hc
  dsimp only
  change m ≤ 3 + 3 * (∑ y ∈ A, if move y g ∈ A then 1 else 0) + _
  unfold m
  omega

end GI.Splitting
