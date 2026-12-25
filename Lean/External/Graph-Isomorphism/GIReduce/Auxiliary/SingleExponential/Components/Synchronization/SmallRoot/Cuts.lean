module

public import GIReduce.Auxiliary.SingleExponential.Operators.Slices

@[expose] public section

/-!
# A common transversal for the two radical tables

Take supported derived groups inside the center stabilizer H.
Intersect the passive side with a single leaf stabilizer A before
enumerating tails. This costs at most one extra factor [G : A].
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open Recursion Centers

namespace Cuts

variable {G I X : Type} [Group G] [Fintype X] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts G s I) (H A : Subgroup G) (d : Finset I)

abbrev embed : side p H d →* G := H.subtype.comp (side p H d).subtype

abbrev active := (side p H d).map H.subtype

abbrev passive := active p H dᶜ ⊓ A

abbrev body := passive p H A d ⊔ active p H d

omit [DecidableEq I] in
theorem range : (embed p H d).range = active p H d := by
  rw [embed,MonoidHom.range_comp,Subgroup.range_subtype]

theorem commute (g : G) (hg : g ∈ passive p H A d) (x : side p H d) :
    g * embed p H d x = embed p H d x * g := by
  obtain ⟨a,ha,rfl⟩ := hg.1
  exact congrArg H.subtype (cross p H disjoint_compl_left a ha x.val x.property)

def cap (s n : ℕ) := (2 ^ (2*s) * n)^2 * n * n

variable [Finite G]

private theorem relative (u v : Subgroup G) : u.relIndex v ≤ u.index := by
  rw [← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero)

theorem bound (π : G →* Equiv.Perm X) (inj : Function.Injective π)
    {n : ℕ} (h : H.index ≤ n) (a : A.index ≤ n) :
    (body p H A d).index ≤ cap (Fintype.card X) n := by
  let K := side p H dᶜ ⊓ A.subgroupOf H
  let U := pin p H d (side p H d)
  let V := pin p H dᶜ K
  have e : (U ⊓ V).map H.subtype ≤ body p H A d := by
    rintro _ ⟨g,⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,rfl⟩
    have key : H.subtype x * H.subtype y = H.subtype g :=
      (congrArg₂ (· * ·) ex ey).trans (p.split_mul d g.val)
    rw [← key,body,sup_comm]
    exact Subgroup.mul_mem_sup ⟨x,hx,rfl⟩ ⟨⟨y,hy.1,rfl⟩,hy.2⟩
  let b := 2 ^ (2 * Fintype.card X)
  have hu : U.index ≤ b*n :=
    (pin_index p H d _).trans (Nat.mul_le_mul (derived H π _ inj) h)
  have low : (A.subgroupOf H).relIndex (slice p H dᶜ) ≤ n :=
    (relative _ _).trans ((relative A H).trans a)
  have hv : V.index ≤ b*n*n := by
    apply (pin_index p H dᶜ _).trans
    exact Nat.mul_le_mul (Subgroup.relIndex_inf_le.trans
      (Nat.mul_le_mul (derived H π _ inj) low)) h
  apply (Subgroup.index_antitone e).trans
  rw [Subgroup.index_map_subtype,cap,pow_two]
  refine (Nat.mul_le_mul (Subgroup.index_inf_le.trans (Nat.mul_le_mul hu hv)) h).trans_eq ?_
  simp only [b,mul_assoc]

end Cuts

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
