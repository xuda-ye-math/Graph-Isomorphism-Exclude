module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Factors

@[expose] public section

/-!
# The local projective image factors through a single automorphism group

Only the stabilizer of the chosen factor is used. Other factors in
the same layer may still move. The discrepancy character on the
chosen perfect group is trivial, so its centralizer acts by scalars.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Power

open GI.FiniteAlgebra Module GI.Simple

variable {I T H F X : Type} [DecidableEq I] [Group T] [Group H]
    (α : H →* MulAut (I → T)) (i : I) (hm : ∀ g, Moves (α g) i i)

def entry (g : H) (t : T) := α g (Pi.mulSingle i t) i

include hm in
theorem entry_single (g : H) (t : T) :
    α g (Pi.mulSingle i t) = Pi.mulSingle i (entry α i g t) :=
  single_eq ((hm g _).mp (single_in i t))

omit hm in
theorem entry_one (t : T) : entry α i 1 t = t := by
  rw [entry,map_one,MulAut.one_apply,Pi.mulSingle_eq_same]

include hm in
theorem entry_mul (g h : H) (t : T) : entry α i (g*h) t = entry α i g (entry α i h t) := by
  rw [entry,map_mul,MulAut.mul_apply,entry_single α i hm h]
  rfl

def readFactor : H →* MulAut T where
  toFun g :=
    { toFun := entry α i g
      invFun := entry α i g⁻¹
      left_inv t := by rw [← entry_mul α i hm,inv_mul_cancel,entry_one]
      right_inv t := by rw [← entry_mul α i hm,mul_inv_cancel,entry_one]
      map_mul' t u := congrFun
        (map_mul ((α g).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => T) i)) t u) i }
  map_one' := MulEquiv.ext (entry_one α i)
  map_mul' g h := MulEquiv.ext (entry_mul α i hm g h)

variable [Field F] [AddCommGroup X] [Module F X] {τ : ProjectiveRight F (I → T) X}
    {i} (B : MatrixFactor τ i)
    (σ : ProjectiveRight F H (Fin B.n → F)) (L : H → X ≃ₗ[F] X)
    (hc : ∀ g A, B.sub ((σ.act g).conj A) = (L g).conj (B.sub A))
    (hn : ∀ g t, ∃ c : Fˣ, (L g).conj (τ.act t).toLinearMap =
      (c : F) • (τ.act (α g⁻¹ t)).toLinearMap)

include hm hc hn in
theorem MatrixFactor.kernel [Group.IsPerfect T] :
    Normalized.ScalarKernel σ (readFactor α i hm) := by
  apply Normalized.perfect_kernel B.action σ _ B.full
  intro g t
  obtain ⟨c,h⟩ := hn g (Pi.mulSingle i t)
  refine ⟨c,B.inj ?_⟩
  rw [hc,B.apply,map_smul,B.apply,h,entry_single α i hm]
  rfl

include hm hc hn in
theorem MatrixFactor.order [Group.IsPerfect T] [Finite T] [Finite H] :
    Nat.card σ.conjugation.left.range ≤ Nat.card (MulAut T) := by
  have h : (readFactor α i hm).ker ≤ σ.conjugation.left.ker :=
    fun g hg => (in_kernel_iff σ g).mpr
      (MatrixFactor.kernel α hm B σ L hc hn g (MonoidHom.mem_ker.mp hg))
  have he := Subgroup.index_antitone h
  rw [Subgroup.index_ker,Subgroup.index_ker] at he
  exact he.trans (readFactor α i hm).range.card_le_card_group

end GI.Vector.Coordinates.ChiefSection.Power
