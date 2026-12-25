module

public import GITheory.Group.Semisimple.Outer

@[expose] public section

/-!
# Abelian factors of automorphism groups on a simple power

The index permutation costs at most 4^(r-1). Its kernel is a subdirect
product of almost simple groups, all containing the inner automorphisms
of the corresponding coordinate.
-/

namespace GI.Simple

variable {T ι : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (P : Subgroup (MulAut (ι → T)))

noncomputable def onIndices : P →* Equiv.Perm ι :=
  factorPerm.comp P.subtype

noncomputable def onFixed : (onIndices P).ker →* FixedFactors ι T :=
  (P.subtype.comp (onIndices P).ker.subtype).codRestrict _ (fun x => x.property)

noncomputable def localAut (i : ι) : (onIndices P).ker →* MulAut T :=
  (coordinateAut i).comp (onFixed P)

theorem local_separate (x : (onIndices P).ker) (hx : ∀ i, localAut P i x = 1) : x = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply MulEquiv.ext
  intro g
  funext i
  change (onFixed P x).val g i = g i
  rw [← coordinateAut_eval]
  exact congrArg (fun e : MulAut T => e (g i)) (hx i)

theorem inner_local (hp : inner (ι → T) ≤ P) (i : ι) :
    inner T ≤ (localAut P i).range := by
  rintro _ ⟨a,rfl⟩
  let g : ι → T := fun _ => a
  let e : P := ⟨MulAut.conj g,hp ⟨g,rfl⟩⟩
  let x : (onIndices P).ker := ⟨e,factorPerm_conj g⟩
  exact ⟨x,MulEquiv.ext fun _ => rfl⟩

variable [Finite ι] [Finite T]

theorem automorphisms_power (hp : inner (ι → T) ≤ P) :
    abelianOrder P ≤ (4 * outerMax T)^(Nat.card ι) := by
  let _ := Fintype.ofFinite ι
  have hk : abelianOrder (onIndices P).ker ≤ (outerMax T)^(Nat.card ι) := by
    have hs := abelianOrder.subdirect Finset.univ (localAut P) (fun x hx =>
      local_separate _ x (fun i => hx i (Finset.mem_univ _)))
    apply hs.trans
    rw [Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => almost_simple _ (inner_local P hp i))
  rw [abelianOrder.kernel (onIndices P),mul_comm,mul_pow]
  exact Nat.mul_le_mul ((abelianOrder.permutation _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) hk

theorem conjugation_order {Q : Type*} [Group Q] {M : Subgroup Q} [M.Normal]
    (e : M ≃* (ι → T)) :
    abelianOrder (conjugation e).range ≤ (4 * outerMax T)^(Nat.card ι) := by
  apply automorphisms_power
  rintro _ ⟨x,rfl⟩
  exact ⟨(e.symm x).val,by rw [conjugation_inner,e.apply_symm_apply]⟩

end GI.Simple
