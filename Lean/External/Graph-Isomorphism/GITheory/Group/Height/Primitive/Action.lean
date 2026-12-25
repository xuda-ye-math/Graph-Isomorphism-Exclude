module

public import GITheory.Group.Height.Primitive.Estimate
public import GITheory.Group.Height.Giant.Projection
public import GITheory.Group.Semisimple.Power
public import GITheory.Group.Primitive.Restricted

@[expose] public section

/-!
# The height of a group with a transitive normal subgroup

The position group permutes the simple factors. In the kernel each
coordinate action contains all the inner automorphisms, so it suffices
to pay for one simple group and the height of the outer image.
-/

namespace GI.Height.Primitive

open GI.Simple

variable {T I G X : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Finite I] [Group G] [Finite G] [Finite X] {M : Subgroup G} [M.Normal]
    {ρ : RightAction G X} {e : ℕ}

theorem almost_simple (P : Subgroup (MulAut T)) (hp : inner T ≤ P)
    (he : OuterBudget.Fits T e) : At (price T + e) P := by
  have ht : P.comap MulAut.conj = ⊤ := top_unique (fun x _ => hp ⟨x,rfl⟩)
  apply At.kernel (Giant.project P) _ (he _)
  apply At.equiv _ (Giant.innerEquiv P)
  rw [ht]
  exact (At.simple T).equiv Subgroup.topEquiv.symm

theorem power (P : Subgroup (MulAut (I → T))) (hp : inner (I → T) ≤ P)
    (he : OuterBudget.Fits T e) :
    At (price T + e + 256 * multiplier * Nat.card I) P := by
  apply At.kernel (onIndices P) _ (At.permutation _)
  apply At.subdirect (H := fun i => (localAut P i).range)
    (fun i => (localAut P i).rangeRestrict) (fun i => (localAut P i).rangeRestrict_surjective)
  · exact fun x hx => local_separate P x (fun i => congrArg Subtype.val (hx i))
  exact fun i => almost_simple _ (inner_local P hp i) he

omit [M.Normal] [Finite G] in
theorem centralizer (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (x : X) :
    Nat.card (Subgroup.centralizer (M : Set G)) ≤ Nat.card X := by
  have h := RightAction.free_centralizer hf ht x
  exact Nat.card_le_card_of_injective (fun g => ρ.act x g.val)
    (fun g k he => Subtype.ext (h.unique g.property k.property he))

theorem transitive_power (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (x : X) (f : M ≃* (I → T))
    (he : OuterBudget.Fits T e) :
    At (multiplier * Nat.log 2 (Nat.card X) +
      (price T + e + 256 * multiplier * Nat.card I)) G := by
  apply At.kernel (conjugation f)
  · rw [conjugation_kernel]
    exact (At.scaled_mass _).mono (Nat.mul_le_mul_left _
      ((mass.le_log _).trans (Nat.log_mono_right (centralizer hf ht x))))
  apply power _ _ he
  rintro _ ⟨a,rfl⟩
  exact ⟨(f.symm a).val,by rw [conjugation_inner,f.apply_symm_apply]⟩

theorem transitive_small (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (x : X) (hm : Nat.card M ≤ Nat.card X) :
    volume G ≤ (1024 * (Nat.log 2 (Nat.card X) + 1))^2 := by
  let l := Nat.log 2 (Nat.card X) + 1
  have hu : Nat.card X ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) _).le
  let f := conjugation (MulEquiv.refl M)
  have hk : f.ker = Subgroup.centralizer (M : Set G) := conjugation_kernel _
  have hb : Nat.card G ≤ 2^(l^2+l) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,hk,pow_add]
    exact Nat.mul_le_mul (f.range.card_le_card_group.trans (aut_square (hm.trans hu)))
      ((centralizer hf ht x).trans hu)
  exact (volume.le_log _).trans ((Nat.log_mono_right hb).trans (by
    rw [Nat.log_pow (by decide : 1 < 2)]
    unfold l
    nlinarith))

end GI.Height.Primitive

