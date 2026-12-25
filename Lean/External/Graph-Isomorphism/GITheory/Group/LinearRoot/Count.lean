module

public import GITheory.Group.LinearRoot.Five
public import GITheory.Group.LinearRoot.Preserve

@[expose] public section

/-!
# Counting automorphisms via the elementary generators

A conjugate of a transvection can be specified by two coordinate
vectors. This pays for four of the five generators. Since PSL has
trivial center, the fifth generator costs exactly the factor removed
by passage to the outer group.
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

local notation "u" => SpecialLinearGroup.transvection
local notation "π" => proj ι F

def rankOne (ι F : Type*) [Fintype ι] [DecidableEq ι] [Field F] :
    Set (ProjectiveSpecialLinearGroup ι F) :=
  {z | ∃ v w : ι → F, ∃ a : SpecialLinearGroup ι F,
    a.val = 1 + vecMulVec v w ∧ proj ι F a = z}

theorem rankOne_size [Finite F] :
    (rankOne ι F).ncard ≤ Nat.card F ^ (Nat.card ι * 2) := by
  have hf (z : rankOne ι F) : ∃ v w : ι → F, ∃ a : SpecialLinearGroup ι F,
      a.val = 1 + vecMulVec v w ∧ π a = z.val := z.property
  choose v w a ha hb using hf
  let f (z : rankOne ι F) := (v z,w z)
  have hi : Function.Injective f := by
    intro z y he
    have hv : v z = v y := congrArg Prod.fst he
    have hw : w z = w y := congrArg Prod.snd he
    have he' : a z = a y := Subtype.ext (by rw [ha,ha,hv,hw])
    exact Subtype.ext ((hb z).symm.trans ((congrArg (proj ι F) he').trans (hb y)))
  have h := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_coe_set_eq,Nat.card_prod,Nat.card_fun,← pow_two,← pow_mul] at h

theorem conj_rankOne {i j : ι} (hij : i ≠ j) (b : F) (g : SpecialLinearGroup ι F) :
    π (g⁻¹ * u hij b * g) ∈ rankOne ι F := by
  have he : single i j b = vecMulVec (Pi.single i b) (Pi.single j 1) := by
    ext k l
    rw [vecMulVec_apply]
    by_cases hi : i = k
    · subst k
      by_cases hj : j = l
      · subst l; simp
      · simp [hj,Ne.symm hj]
    · simp [hi,Ne.symm hi]
  refine ⟨g⁻¹.val *ᵥ Pi.single i b, Pi.single j 1 ᵥ* g.val, _,?_,rfl⟩
  rw [coe_mul,coe_mul,transvection_coe,he,mul_add,mul_one,add_mul,
    ← coe_mul,inv_mul_cancel,coe_one,mul_vecMulVec,vecMulVec_mul]

theorem image_rankOne [Finite F] (hn : 3 ≤ Fintype.card ι)
    (i j : ι) (hij : i ≠ j) (a : F) (e : MulAut (ProjectiveSpecialLinearGroup ι F)) :
    e (π (u hij a)) ∈ rankOne ι F := by
  have hx : ∃ k : ι, i ≠ k ∧ j ≠ k := by
    by_contra! h
    have ht : (Finset.univ : Finset ι) ⊆ {i,j} := by
      intro k _
      by_cases hi : i = k
      · simp [hi]
      · simp [h k hi]
    have hc := Finset.card_le_card ht
    rw [Finset.card_univ, Finset.card_pair hij] at hc
    omega
  obtain ⟨k,hik,hjk⟩ := hx
  obtain ⟨t,b,ht⟩ := preserve hij hik hjk a e
  obtain ⟨g,rfl⟩ := proj_surj t
  have he : e (π (u hij a)) = π (g⁻¹ * u hij b * g) := by
    rw [map_mul,map_mul,map_inv,← ht,← mul_assoc,← mul_assoc,
      inv_mul_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
  rw [he]
  exact conj_rankOne hij b g

theorem proj_conj_injective [Finite F] [Nontrivial ι] :
    Function.Injective (MulAut.conj (G := ProjectiveSpecialLinearGroup ι F)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro z hz
  have hc (g : ProjectiveSpecialLinearGroup ι F) : Commute z g := by
    have he := DFunLike.congr_fun (MonoidHom.mem_ker.mp hz) g
    exact mul_inv_eq_iff_eq_mul.mp he
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  obtain ⟨a,rfl⟩ := centralizer z hij (fun _ _ => hc _) (fun _ _ => hc _)
  have hm := commute_lift (u hij a) hij.symm 1 (hc _)
  have he := congrArg (fun M : Matrix ι ι F => M i i) (commute_single _ _ hm)
  have ha : a = 0 := by
    simpa [mul_single_apply_same,single_mul_apply_of_ne _ _ _ _ _ hij,transvection_coe,
      one_apply_ne hij] using he
  simp [ha]

open scoped MatrixGroups

theorem outer_count [Finite F] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Simple.Outer PSL(n+2,F)) ≤ Nat.card F ^ ((n+2)*2*4) := by
  let G := PSL(n+2,F)
  have ho : Nat.card (Simple.inner G) = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective proj_conj_injective).toEquiv).symm
  have hh : 3 ≤ Fintype.card (Fin (n+2)) := by simp; omega
  have h := count (proj (Fin (n+2)) F) proj_surj _ (image_rankOne hh)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner G),ho,mul_comm] at h
  refine (Nat.le_of_mul_le_mul_left h Nat.card_pos).trans ?_
  have hs := rankOne_size (F := F) (ι := Fin (n+2))
  rw [Nat.card_fin] at hs
  rw [pow_mul]
  exact Nat.pow_le_pow_left hs _

end GI.LinearRoot
