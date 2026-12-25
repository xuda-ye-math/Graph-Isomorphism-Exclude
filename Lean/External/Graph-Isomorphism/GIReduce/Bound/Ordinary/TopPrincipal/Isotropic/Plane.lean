module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Lines
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intertwine
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Independence

@[expose] public section

/-!
# The fourth tensor power on a normalized projective matrix basis

The two profiles cut out the isotropic plane. Their product gives a
commuting family of the full diagonal dimension. Simultaneous
eigenlines give the basis permuted by the fourth power.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame

variable {F V I G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]

theorem plane [Finite F] [FiniteDimensional F V] [Nontrivial V] [Fintype I]
    (σ : ProjectiveRight F G V) (B : Basis I F (End F V)) (r : ℕ) [Fact r.Prime]
    (hc : ∀ i j, ∃ c : F, Rel (B i) (B j) (B i) c)
    (hr : ∀ i, ∃ c : Fˣ, B i ^ r = (c : F) • (1 : End F V))
    (hp : ∀ i, B i ^ (Nat.card F - 1) = 1)
    (hn : ∀ g i, ∃ (j : I) (c : F), Rel (B i) (σ.act g).toLinearMap (B j) c) :
    Nonempty (LineBasis (projectiveFour σ)) := by
  obtain ⟨u,v,hu,hu',hv,hv',huu,hvv,huv⟩ := Profile.plane r
  have hcomm {w z : Profile} (hwz : r ∣ w.dot z) (i j : I) :
      Commute (w.op (B i)) (z.op (B j)) := by
    obtain ⟨c,hc⟩ := hc i j
    exact hc.isotropic hwz (B.ne_zero j) (hr i)
  have hpow (i : I × I) : operators u v B i ^ (Nat.card F - 1) = 1 := by
    rw [operators, (hcomm huv _ _).mul_pow, u.op_pow (hp _), v.op_pow (hp _), one_mul]
  have hne (i : I × I) : operators u v B i ≠ 0 := by
    have : Nontrivial (FourthPower.Space F V) := finrank_pos_iff.mp
      (by rw [FourthPower.dimension]; exact pow_pos (finrank_pos_iff.mpr inferInstance) _)
    exact (IsUnit.of_pow_eq_one (hpow i) (Nat.sub_pos_of_lt Finite.one_lt_card).ne').ne_zero
  refine normalized (projectiveFour σ) (operators u v B)
    (independent_operators u v hu hu' hv hv' B hne) (number B) ?_ hpow ?_
  · rintro ⟨i,j⟩ ⟨k,l⟩
    exact ((hcomm huu i k).mul_right (hcomm huv i l)).mul_left
      ((hcomm huv k j).symm.mul_right (hcomm hvv j l))
  · rintro g ⟨i,j⟩
    obtain ⟨k,c,hk⟩ := hn g i
    obtain ⟨l,d,hl⟩ := hn g j
    obtain ⟨a,ha⟩ := hk.diagonal u
    obtain ⟨b,hb⟩ := hl.diagonal v
    have h := ha.mul hb
    unfold Rel at h
    exact ⟨(k,l), a*b, fun x => DFunLike.congr_fun h x⟩

end GI.Vector.Coordinates.Isotropic
