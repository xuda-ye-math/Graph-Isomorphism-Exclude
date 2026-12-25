module

public import GITheory.Group.LinearRoot.Elements

@[expose] public section

/-!
# The Heisenberg subgroup at two distinct coordinates

The elementary matrices in a prescribed row and column generate a
p-group in the defining characteristic. Each family commutes within
itself, and the row family normalizes the column family.
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable {p : ℕ} [CharP F p] {i j k l : ι}

local notation "u" => SpecialLinearGroup.transvection

omit [CharP F p] in
theorem root_commute (hij : i ≠ j) (hkl : k ≠ l) (hil : i ≠ l) (hkj : k ≠ j)
    (a b : F) : Commute (u hij a) (u hkl b) := by
  apply eq_of_apply
  intro v r
  simp [mul_smul,root_apply,hil.symm,hkj.symm,add_right_comm]

omit [CharP F p] in
theorem root_pow (hij : i ≠ j) (a : F) (n : ℕ) : (u hij a)^n = u hij (n • a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,succ_nsmul,transvection_add]

theorem root_char (p : ℕ) [CharP F p] (hij : i ≠ j) (a : F) : (u hij a)^p = 1 := by
  rw [root_pow,nsmul_eq_mul,CharP.cast_eq_zero F p,zero_mul,transvection_coeff_zero]

private theorem p_closure {G : Type*} [Group G] {s : Set G} (hc : s.Pairwise Commute)
    (hp : ∀ x ∈ s, x^p = 1) : IsPGroup p (Subgroup.closure s) := by
  let := Subgroup.isMulCommutative_closure hc
  intro x
  refine ⟨1,?_⟩
  rw [pow_one]
  apply Subtype.ext
  change x.val ^ p = 1
  refine Subgroup.closure_induction (p := fun g _ => g^p = 1) (fun _ h => hp _ h)
    (one_pow _) ?_ ?_ x.property
  · intro a b ha hb hpa hpb
    have h : Commute a b :=
      congrArg Subtype.val (mul_comm' (⟨a,ha⟩ : Subgroup.closure s) ⟨b,hb⟩)
    rw [h.mul_pow,hpa,hpb,mul_one]
  · intro a _ hpa
    rw [inv_pow,hpa,inv_one]

def rowRoots (i : ι) : Set (SpecialLinearGroup ι F) :=
  {g | ∃ k, ∃ h : i ≠ k, ∃ a : F, u h a = g}

def colRoots (j : ι) : Set (SpecialLinearGroup ι F) :=
  {g | ∃ k, ∃ h : k ≠ j, ∃ a : F, u h a = g}

theorem row_p (i : ι) : IsPGroup p (Subgroup.closure (rowRoots (F := F) i)) := by
  apply p_closure
  · rintro _ ⟨k,hk,a,rfl⟩ _ ⟨l,hl,b,rfl⟩ _
    exact root_commute hk hl hl hk _ _
  · rintro _ ⟨k,hk,a,rfl⟩
    exact root_char p hk _

theorem col_p (j : ι) : IsPGroup p (Subgroup.closure (colRoots (F := F) j)) := by
  apply p_closure
  · rintro _ ⟨k,hk,a,rfl⟩ _ ⟨l,hl,b,rfl⟩ _
    exact root_commute hk hl hk hl _ _
  · rintro _ ⟨k,hk,a,rfl⟩
    exact root_char p hk _

omit [CharP F p] in
theorem row_normalizes (hij : i ≠ j) :
    Subgroup.closure (rowRoots (F := F) i) ≤
      Subgroup.normalizer (↑(Subgroup.closure (colRoots (F := F) j)) : Set (SpecialLinearGroup ι F)) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k,hik,a,rfl⟩
  let K := Subgroup.closure (colRoots (F := F) j)
  have hK (b : F) (g : SpecialLinearGroup ι F) (hg : g ∈ K) :
      u hik b * g * (u hik b)⁻¹ ∈ K := by
    have hle : K ≤ K.comap (MulAut.conj (u hik b)).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨l,hlj,c,rfl⟩
      change u hik b * u hlj c * (u hik b)⁻¹ ∈ K
      by_cases h : k = l
      · subst l
        rw [elementary_relation hik hlj hij, mul_assoc, mul_inv_cancel_right]
        exact K.mul_mem (Subgroup.subset_closure ⟨i,hij,_,rfl⟩)
          (Subgroup.subset_closure ⟨k,hlj,_,rfl⟩)
      · rw [(root_commute hik hlj hij (Ne.symm h) b c).eq, mul_inv_cancel_right]
        exact Subgroup.subset_closure ⟨l,hlj,_,rfl⟩
    exact hle hg
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨hK a g,fun he => ?_⟩
  have ht := hK (-a) _ he
  rw [← transvection_inv,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,
    mul_assoc,inv_mul_cancel,mul_one] at ht
  exact ht

theorem heisenberg (hij : i ≠ j) :
    IsPGroup p ↥(Subgroup.closure (colRoots (F := F) j) ⊔ Subgroup.closure (rowRoots i)) :=
  (col_p j).to_sup_of_normal_left' (row_p i) (row_normalizes hij)

end GI.LinearRoot
