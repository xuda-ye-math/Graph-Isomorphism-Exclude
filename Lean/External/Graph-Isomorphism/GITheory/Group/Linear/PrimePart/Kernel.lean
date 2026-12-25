module

public import GITheory.Group.Linear.Family.Restriction
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# The prime-to-characteristic part under a submodule restriction

The kernel acting trivially on a submodule and its quotient consists
of shears. In characteristic p their pth powers are one. Thus the
prime-to-p part of the group order divides the product of the
corresponding parts of the two image orders.
-/

namespace GI.Linear.PrimePart

variable {p : ℕ} [hp : Fact p.Prime]

theorem split_dvd {G A B : Type*} [Group G] [Group A] [Group B] [Finite G]
    (f : G →* A) (g : G →* B) (h : ∀ x, f x = 1 → g x = 1 → x ^ p = 1) :
    ordCompl[p] (Nat.card G) ∣ ordCompl[p] (Nat.card f.range) * ordCompl[p] (Nat.card g.range) := by
  let q := f.rangeRestrict.prod g.rangeRestrict
  have hk : IsPGroup p q.ker := by
    intro x
    have hx := MonoidHom.mem_ker.mp x.property
    refine ⟨1,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow,pow_one]
    exact h x.val (congrArg (fun y => y.1.val) hx) (congrArg (fun y => y.2.val) hx)
  obtain ⟨n,he⟩ := IsPGroup.iff_card.mp hk
  have hd := Subgroup.card_subgroup_dvd_card q.range
  rw [Nat.card_prod] at hd
  rw [← q.ker.card_mul_index,Subgroup.index_ker,he,Nat.ordCompl_mul,
    Nat.ordCompl_self_pow hp.out,one_mul,← Nat.ordCompl_mul]
  exact Nat.ordCompl_dvd_ordCompl_of_dvd hd p

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

omit [Fact p.Prime] in
theorem shear [CharP K p] (U : Submodule K V) (e : V ≃ₗ[K] V)
    (hf : ∀ x ∈ U, e x = x) (hq : ∀ x, e x - x ∈ U) : e^p = 1 := by
  apply LinearEquiv.ext
  intro x
  have he (i : ℕ) : (e^i) x = i • (e x - x) + x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,hf _ (hq x),succ_nsmul,
        add_assoc,sub_add_cancel]
  rw [he,← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul,zero_add]
  rfl

variable {H : Subgroup (V ≃ₗ[K] V)} {U : Submodule K V}
    (hu : Family.Invariant (G := fun _ : Unit => H) Finset.univ (fun _ => H.subtype) U)

theorem split [Finite H] [CharP K p] :
    ordCompl[p] (Nat.card H) ∣ ordCompl[p] (Nat.card (hu.restrict ()).range) *
      ordCompl[p] (Nat.card (hu.quotient ()).range) := by
  apply split_dvd
  intro g hg hq
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  apply shear U
  · intro x hx
    have h := hu.restrict_apply (Finset.mem_univ ()) g ⟨x,hx⟩
    rw [hg] at h
    exact h.symm
  · intro x
    apply (Submodule.Quotient.eq U).mp
    have h := hu.quotient_apply (Finset.mem_univ ()) g x
    rw [hq] at h
    exact h.symm

end GI.Linear.PrimePart
