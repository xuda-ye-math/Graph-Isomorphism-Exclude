module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Rows
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Linear
public import GITheory.Auxiliary.SingleExponential.Operators.Escape
public import GITheory.Algebra.Finite.Blocks
public import GITheory.Algebra.Finite.InnerMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-!
# Commutants, finite-field automorphism abelianness, and small invariant spaces

For a finite simple `F`-algebra `A` with center field `K` and a proper
semisimple `K`-subalgebra `E < A`:
- the commutant `C_A(E) = Subalgebra.centralizer K (E : Set A)` is a finite
  semisimple `K`-algebra strictly containing the center scalars `K`;
- every ring automorphism group of a finite field is abelian, so the kernel of
  center-field motion inside any permutation subgroup `H` contains `commutator H`
  and therefore has index at most `2 ^ (2 * s)`;
- given a `Leaves` family whose kernels contain the full corner centers and are
  semisimple, conjugation by the leaf witnesses defines a genuine homomorphism
  from a child stabilizer onto the commutant, and applying `Operators.Escape`
  on the field-kernel subgroup followed by coset translates yields a
  stabilizer-invariant `K`-subspace `T_z ⊆ C_A(K_z)` containing `1` and a
  nonscalar, with `finrank K T_z ≤ 2 ^ (8005 * s + 1)`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra Module Equiv
open scoped commutatorElement

/-! ## Section 1: Finite-field automorphisms are abelian -/

section FiniteFieldAut

/-- The ring automorphism group of any finite field is commutative, because
the multiplicative unit group of a finite field is cyclic. -/
theorem ringEquiv_comm_of_finite {K : Type*} [Field K] [Finite K]
    (σ τ : K ≃+* K) (x : K) : σ (τ x) = τ (σ x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    let u : Kˣ := Units.mk0 x hx
    have hσg : ∃ a : ℤ, g ^ a = Units.map σ.toMonoidHom g := by
      simpa [Subgroup.mem_zpowers_iff] using hg (Units.map σ.toMonoidHom g)
    have hτg : ∃ b : ℤ, g ^ b = Units.map τ.toMonoidHom g := by
      simpa [Subgroup.mem_zpowers_iff] using hg (Units.map τ.toMonoidHom g)
    have hu : ∃ c : ℤ, g ^ c = u := by
      simpa [Subgroup.mem_zpowers_iff] using hg u
    obtain ⟨a, ha⟩ := hσg
    obtain ⟨b, hb⟩ := hτg
    obtain ⟨c, hc⟩ := hu
    have hcomm :
        Units.map σ.toMonoidHom (Units.map τ.toMonoidHom u) =
          Units.map τ.toMonoidHom (Units.map σ.toMonoidHom u) := by
      rw [← hc, map_zpow, map_zpow, map_zpow, map_zpow, ← hb, ← ha,
        map_zpow, map_zpow, ← ha, ← hb, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      ring_nf
    have hval := congrArg Units.val hcomm
    simpa [u] using hval

/-- Any homomorphism from a group `G` into the ring automorphisms of a finite
field kills the commutator subgroup. -/
theorem commutator_le_ker_ringEquiv {G K : Type*} [Group G] [Field K] [Finite K]
    (φ : G →* (K ≃+* K)) : commutator G ≤ φ.ker := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  change ⁅a, b⁆ ∈ φ.ker
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  ext x
  exact ringEquiv_comm_of_finite (φ a) (φ b) x

/-- The kernel of any action on a finite field by a permutation group of degree
`s` has index at most `2 ^ (2 * s)`. -/
theorem ker_ringEquiv_index_le {G X K : Type} [Group G] [Fintype X] [Field K] [Finite K]
    (π : G →* Perm X) (hinj : Function.Injective π) (φ : G →* (K ≃+* K)) :
    φ.ker.index ≤ 2 ^ (2 * Fintype.card X) := by
  let _ : Finite G := Finite.of_injective π hinj
  have hpos : 0 < (commutator G).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hdvd : φ.ker.index ∣ (commutator G).index :=
    Subgroup.index_dvd_of_le (commutator_le_ker_ringEquiv φ)
  exact (Nat.le_of_dvd hpos hdvd).trans (Escape.derived_index π hinj)

end FiniteFieldAut

/-! ## Section 2: Commutant of a proper semisimple `K`-subalgebra in a simple corner -/

section CommutantAlgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The commutant of a `K`-subalgebra `E` inside `A`. -/
def commutant (E : Subalgebra K A) : Subalgebra K A :=
  Subalgebra.centralizer K (E : Set A)

theorem mem_commutant_iff {E : Subalgebra K A} {a : A} :
    a ∈ commutant E ↔ ∀ e ∈ E, e * a = a * e :=
  Subalgebra.mem_centralizer_iff K

/-- Finite-sup dimension bound for submodules. -/
private theorem finrank_finset_sup_le {ι V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (s : Finset ι) (U : ι → Submodule K V) :
    finrank K ↥(s.sup U) ≤ ∑ i ∈ s, finrank K ↥(U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U a) (s.sup U)
    omega

/-- Matrix algebra `Matrix (Fin q) (Fin q) K` is `K`-algebra isomorphic to
`Module.End K (Fin q → K)`. -/
private def matrixEndEquiv (q : ℕ) :
    Matrix (Fin q) (Fin q) K ≃ₐ[K] Module.End K (Fin q → K) :=
  Matrix.toLinAlgEquiv'

private theorem commutant_end_isSemisimple [Finite K] {q : ℕ}
    (E : Subalgebra K (Module.End K (Fin q → K))) [IsSemisimpleRing E] :
    IsSemisimpleRing (commutant E) := by
  let V := Fin q → K
  let : Module E V := Module.compHom V E.val.toRingHom
  let _ : Module.Finite E V := Module.Finite.of_finite
  let equiv : Module.End E V ≃+* commutant E :=
    { toFun := fun f =>
        ⟨{ toFun := f
           map_add' := map_add f
           map_smul' := fun r v => by
             have hr : ∀ w : V, algebraMap K E r • w = r • w := fun w => by
               change ((algebraMap K (Module.End K V) r) : Module.End K V) w = r • w
               simp
             change f (r • v) = r • f v
             rw [← hr v, map_smul, hr (f v)] },
         mem_commutant_iff.mpr fun e he => LinearMap.ext fun v => by
           change e (f v) = f (e v)
           exact (f.map_smul ⟨e, he⟩ v).symm⟩
      invFun := fun a =>
        { toFun := a.val
          map_add' := map_add a.val
          map_smul' := fun e v => by
            have hc := (mem_commutant_iff.mp a.property) e.val e.property
            exact (LinearMap.congr_fun hc v).symm }
      left_inv := fun _ => LinearMap.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
  have _ : IsSemisimpleRing (Module.End E V) := IsSemisimpleRing.moduleEnd E V
  exact equiv.isSemisimpleRing

private theorem commutant_end_ne_bot [Finite K] {q : ℕ} (hq : 0 < q)
    (E : Subalgebra K (Module.End K (Fin q → K))) [IsSemisimpleRing E] (hE : E ≠ ⊤) :
    commutant E ≠ ⊥ := by
  intro hbot
  let V := Fin q → K
  have hV_nontriv : Nontrivial V := by
    refine ⟨Pi.single ⟨0, hq⟩ 1, 0, fun h => ?_⟩
    have h0 := congrFun h ⟨0, hq⟩
    rw [Pi.single_eq_same] at h0
    exact one_ne_zero h0
  have hscalar : ∀ f : Module.End K V, (∀ e ∈ E, e * f = f * e) →
      ∃ r : K, f = algebraMap K (Module.End K V) r := by
    intro f hf
    have hmem : f ∈ (⊥ : Subalgebra K (Module.End K V)) := hbot ▸ (mem_commutant_iff.mpr hf)
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
    exact ⟨r, hr.symm⟩
  let _ : Finite (Module.End K V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Finite E := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Module.Finite K E := Module.Finite.of_finite
  obtain ⟨n, D, d, hD, hA, _, hd, ⟨e⟩, hdimE⟩ := GI.FiniteAlgebra.finite_blocks K E
  -- Every block idempotent is central in E, hence scalar on V.
  let idem (i : Fin n) : E := e.symm (Pi.single i 1)
  have hidem_scalar (i : Fin n) : ∃ r : K, (idem i).val = algebraMap K (Module.End K V) r := by
    apply hscalar (idem i).val
    intro x hx
    have hcomm : (⟨x, hx⟩ : E) * idem i = idem i * ⟨x, hx⟩ := by
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      ext j r c
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Pi.single_eq_of_ne hji]
    exact congrArg Subtype.val hcomm
  have hidem_ne_zero (i : Fin n) : (idem i).val ≠ 0 := by
    intro hz
    have h0 : idem i = 0 := Subtype.ext hz
    have h1 : (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) (D i)) :
        ∀ j, Matrix (Fin (d j)) (Fin (d j)) (D j)) = 0 := by
      rw [← e.apply_symm_apply (Pi.single i 1)]
      change e (idem i) = 0
      rw [h0, map_zero]
    have hpos : 0 < d i := Nat.pos_of_ne_zero (NeZero.ne (d i))
    have h10 := congrFun (congrFun (congrFun h1 i) ⟨0, hpos⟩) ⟨0, hpos⟩
    let _ : Field (D i) := hD i
    simp at h10
  have hidem_one (i : Fin n) : (idem i).val = 1 := by
    obtain ⟨r, hr⟩ := hidem_scalar i
    have hsq : idem i * idem i = idem i := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply]
      ext j a b
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Pi.single_eq_of_ne hji]
    have hvalsq : (idem i).val * (idem i).val = (idem i).val := congrArg Subtype.val hsq
    rw [hr, ← map_mul] at hvalsq
    have hrr : r * r = r := by
      obtain ⟨v, w, hvw⟩ := hV_nontriv
      have hv : v - w ≠ 0 := sub_ne_zero.mpr hvw
      have hev := LinearMap.congr_fun hvalsq (v - w)
      have hsc : (r * r - r) • (v - w) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr hev
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsc).resolve_right hv)
    have hfac : r * (r - 1) = 0 := by rw [mul_sub, mul_one, hrr, sub_self]
    rcases mul_eq_zero.mp hfac with rfl | hr1
    · rw [map_zero] at hr
      exact absurd hr (hidem_ne_zero i)
    · rw [sub_eq_zero.mp hr1, map_one] at hr
      exact hr
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hsub : Subsingleton (∀ i : Fin 0, Matrix (Fin (d i)) (Fin (d i)) (D i)) := inferInstance
    have h10 : (1 : E) = 0 := e.injective (Subsingleton.elim _ _)
    have h10' : (1 : Module.End K V) = 0 := congrArg Subtype.val h10
    obtain ⟨v, w, hvw⟩ := hV_nontriv
    have hv := LinearMap.congr_fun h10' (v - w)
    exact sub_ne_zero.mpr hvw hv
  have hn_eq_one : n = 1 := by
    by_contra hne
    have h2 : 1 < n := by omega
    let i0 : Fin n := ⟨0, hn_pos⟩
    let i1 : Fin n := ⟨1, h2⟩
    have hne01 : i0 ≠ i1 := fun h => by
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have hmul0 : idem i0 * idem i1 = 0 := by
      apply e.injective
      rw [map_mul, map_zero, e.apply_symm_apply, e.apply_symm_apply]
      ext j a b
      by_cases hj : j = i0
      · subst hj
        simp [Pi.single_eq_of_ne hne01]
      · simp [Pi.single_eq_of_ne hj]
    have h10 : (1 : Module.End K V) = 0 := by
      have := congrArg Subtype.val hmul0
      change (idem i0).val * (idem i1).val = 0 at this
      rwa [hidem_one i0, hidem_one i1, mul_one] at this
    obtain ⟨v, w, hvw⟩ := hV_nontriv
    exact sub_ne_zero.mpr hvw (LinearMap.congr_fun h10 (v - w))
  let i0 : Fin n := ⟨0, hn_pos⟩
  let _ : Field (D i0) := hD i0
  let _ : Algebra K (D i0) := hA i0
  let _ : NeZero (d i0) := hd i0
  have hd0_pos : 0 < d i0 := Nat.pos_of_ne_zero (NeZero.ne (d i0))
  -- Identify E ≃ₐ[K] Matrix (Fin (d i0)) (Fin (d i0)) (D i0).
  let proj : (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃ₐ[K]
      Matrix (Fin (d i0)) (Fin (d i0)) (D i0) :=
    { toFun := fun f => f i0
      invFun := fun M j =>
        have hj : j = i0 := Fin.ext (by omega)
        hj ▸ M
      left_inv := fun f => by
        funext j
        have hj : j = i0 := Fin.ext (by omega)
        subst hj
        rfl
      right_inv := fun M => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let e1 : E ≃ₐ[K] Matrix (Fin (d i0)) (Fin (d i0)) (D i0) := e.trans proj
  -- Every scalar matrix in M_{d0}(D0) is central in E, hence a K-scalar, so finrank K D0 = 1.
  have hD0_surj : Function.Surjective (algebraMap K (D i0)) := by
    intro c
    let x : E := e1.symm (Matrix.scalar (Fin (d i0)) c)
    obtain ⟨r, hr⟩ := hscalar x.val (fun y hy => by
      have hcomm : (⟨y, hy⟩ : E) * x = x * ⟨y, hy⟩ := by
        apply e1.injective
        rw [map_mul, map_mul, e1.apply_symm_apply]
        ext r s
        simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      exact congrArg Subtype.val hcomm)
    have hxr : x = algebraMap K E r := Subtype.ext hr
    have heq : Matrix.scalar (Fin (d i0)) c = Matrix.scalar (Fin (d i0)) (algebraMap K (D i0) r) := by
      have h1 := congrArg e1 hxr
      rw [e1.apply_symm_apply, e1.commutes] at h1
      exact h1
    have h00 := congrFun (congrFun heq ⟨0, hd0_pos⟩) ⟨0, hd0_pos⟩
    refine ⟨r, ?_⟩
    simpa [Matrix.scalar_apply] using h00.symm
  have hD0_rank : finrank K (D i0) = 1 := by
    have hbij : Function.Bijective (Algebra.ofId K (D i0)) :=
      ⟨(algebraMap K (D i0)).injective, hD0_surj⟩
    have hle := (AlgEquiv.ofBijective (Algebra.ofId K (D i0)) hbij).toLinearEquiv.finrank_eq
    rw [Module.finrank_self] at hle
    exact hle.symm
  -- Decompose V via matrix units u_{a,b} = e1.symm (Matrix.single a b 1).
  let u (a b : Fin (d i0)) : Module.End K V :=
    (e1.symm (Matrix.single a b (1 : D i0))).val
  have hu_mul (a b c d' : Fin (d i0)) :
      u a b * u c d' = if b = c then u a d' else 0 := by
    change ((e1.symm (Matrix.single a b (1 : D i0))) *
      (e1.symm (Matrix.single c d' (1 : D i0)))).val = _
    rw [← map_mul]
    by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left rfl, Matrix.single_mul_single_same, mul_one]
    · rw [ite_eq_right hbc, Matrix.single_mul_single_of_ne _ _ _ _ hbc, map_zero]
      rfl
  have hu_sum : ∑ a : Fin (d i0), u a a = 1 := by
    have hsumM : ∑ a : Fin (d i0), Matrix.single a a (1 : D i0) = 1 := by
      ext r s
      rw [Matrix.sum_apply, Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs]
      · intro a _ ha
        simp [ha]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hsumE : ∑ a : Fin (d i0), e1.symm (Matrix.single a a (1 : D i0)) = 1 := by
      rw [← map_sum, hsumM, map_one]
    simpa [u] using congrArg Subtype.val hsumE
  let W (a : Fin (d i0)) : Submodule K V := LinearMap.range (u a a)
  let a0 : Fin (d i0) := ⟨0, hd0_pos⟩
  -- Every K-linear endomorphism of W a0 extends to a K-linear endomorphism commuting with E.
  have hW0_dim_le_one : finrank K (W a0) ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ finrank K (W a0) := by omega
    let bW := Module.finBasis K (W a0)
    let j0 : Fin (finrank K (W a0)) := ⟨0, by omega⟩
    let j1 : Fin (finrank K (W a0)) := ⟨1, by omega⟩
    let g : Module.End K (W a0) :=
      (bW.coord j0).smulRight (bW j0)
    let G : Module.End K V :=
      ∑ a : Fin (d i0),
        (u a a0).comp (((W a0).subtype.comp g).comp
          ((u a0 a).codRestrict (W a0) fun v => by
            refine ⟨u a0 a v, ?_⟩
            have hm := hu_mul a0 a0 a0 a
            rw [ite_eq_left rfl] at hm
            exact LinearMap.congr_fun hm v))
    have hG_apply (v : V) :
        G v = ∑ a : Fin (d i0), u a a0 (g ⟨u a0 a v, ⟨u a0 a v, by
          have hm := hu_mul a0 a0 a0 a
          rw [ite_eq_left rfl] at hm
          exact LinearMap.congr_fun hm v⟩⟩).val := by
      simp only [G, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        Submodule.coe_subtype]
      exact Finset.sum_congr rfl fun a _ => rfl
    -- G commutes with every matrix unit u b c.
    have hG_comm_u (b c : Fin (d i0)) : u b c * G = G * u b c := by
      apply LinearMap.ext
      intro v
      change u b c (G v) = G (u b c v)
      rw [hG_apply, hG_apply, map_sum]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single b]
        · have hbc : ∀ w : V, u b c (u c a0 w) = u b a0 w := fun w => by
            have hm := hu_mul b c c a0
            rw [ite_eq_left rfl] at hm
            exact LinearMap.congr_fun hm w
          have hba : u a0 b (u b c v) = u a0 c v := by
            have hm := hu_mul a0 b b c
            rw [ite_eq_left rfl] at hm
            exact LinearMap.congr_fun hm v
          rw [hbc]
          have hsub : (⟨u a0 c v, ⟨u a0 c v, by
              have hm := hu_mul a0 a0 a0 c
              rw [ite_eq_left rfl] at hm
              exact LinearMap.congr_fun hm v⟩⟩ : W a0) =
            ⟨u a0 b (u b c v), ⟨u a0 b (u b c v), by
              have hm := hu_mul a0 a0 a0 b
              rw [ite_eq_left rfl] at hm
              exact LinearMap.congr_fun hm (u b c v)⟩⟩ := Subtype.ext hba.symm
          rw [hsub]
        · intro a _ hab
          have hm := hu_mul a0 a b c
          rw [ite_eq_right hab] at hm
          have hz : u a0 a (u b c v) = 0 := LinearMap.congr_fun hm v
          have hsub : (⟨u a0 a (u b c v), hz.symm ▸ (W a0).zero_mem⟩ : W a0) = 0 := Subtype.ext hz
          rw [hsub, map_zero, Submodule.coe_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a _ hac
        have hm := hu_mul b c a a0
        rw [ite_eq_right (Ne.symm hac)] at hm
        exact LinearMap.congr_fun hm _
      · intro h; exact absurd (Finset.mem_univ c) h
    -- Since D i0 = K, E is spanned over K by the matrix units u b c, so G commutes with all of E.
    have hG_comm_E : ∀ x ∈ E, x * G = G * x := by
      intro x hx
      let M := e1 ⟨x, hx⟩
      have hx_eq : x = ∑ b : Fin (d i0), ∑ c : Fin (d i0),
          (hD0_surj (M b c)).choose • u b c := by
        have hM : M = ∑ b : Fin (d i0), ∑ c : Fin (d i0),
            (hD0_surj (M b c)).choose • Matrix.single b c (1 : D i0) := by
          ext b' c'
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single b']
          · rw [Finset.sum_eq_single c']
            · simp only [and_self, ↓reduceIte]
              rw [Algebra.smul_def, mul_one, (hD0_surj (M b' c')).choose_spec]
            · intro c _ hc
              rw [ite_eq_right (fun h => hc h.2), smul_zero]
            · intro h; exact absurd (Finset.mem_univ c') h
          · intro b _ hb
            apply Finset.sum_eq_zero
            intro c _
            rw [ite_eq_right (fun h => hb h.1), smul_zero]
          · intro h; exact absurd (Finset.mem_univ b') h
        have hE_eq : (⟨x, hx⟩ : E) = ∑ b : Fin (d i0), ∑ c : Fin (d i0),
            (hD0_surj (M b c)).choose • e1.symm (Matrix.single b c (1 : D i0)) := by
          apply e1.injective
          rw [map_sum]
          simp_rw [map_sum, map_smul, e1.apply_symm_apply]
          exact hM
        simpa [u] using congrArg Subtype.val hE_eq
      rw [hx_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, hG_comm_u b c]
    obtain ⟨r, hr⟩ := hscalar G hG_comm_E
    -- Evaluate G on bW j0 and bW j1 in W a0 to get r = 1 and r = 0, contradiction.
    have hG_on_W0 (w : W a0) : G w.val = (g w).val := by
      rw [hG_apply]
      have hw0 : u a0 a0 w.val = w.val := by
        obtain ⟨y, hy⟩ := w.property
        rw [← hy]
        have hm := hu_mul a0 a0 a0 a0
        rw [ite_eq_left rfl] at hm
        exact LinearMap.congr_fun hm y
      rw [Finset.sum_eq_single a0]
      · have hsub : (⟨u a0 a0 w.val, ⟨w.val, rfl⟩⟩ : W a0) = w := Subtype.ext hw0
        rw [hsub]
        obtain ⟨y, hy⟩ := (g w).property
        rw [← hy]
        have hm := hu_mul a0 a0 a0 a0
        rw [ite_eq_left rfl] at hm
        exact LinearMap.congr_fun hm y
      · intro a _ ha
        obtain ⟨y, hy⟩ := w.property
        rw [← hy]
        have hm := hu_mul a0 a a0 a0
        rw [ite_eq_right ha] at hm
        have hz : u a0 a (u a0 a0 y) = 0 := LinearMap.congr_fun hm y
        have hsub : (⟨u a0 a (u a0 a0 y), hz.symm ▸ (W a0).zero_mem⟩ : W a0) = 0 := Subtype.ext hz
        rw [hsub, map_zero, Submodule.coe_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ a0) h
    have h0_eq : r • (bW j0).val = (bW j0).val := by
      have h1 := hG_on_W0 (bW j0)
      rw [hr] at h1
      have hg0 : g (bW j0) = bW j0 := by
        simp [g, bW.coord_apply, bW.repr_self]
      rw [hg0] at h1
      exact h1
    have h1_eq : r • (bW j1).val = 0 := by
      have h1 := hG_on_W0 (bW j1)
      rw [hr] at h1
      have hne01 : j0 ≠ j1 := fun h => by
        have := congrArg Fin.val h
        simp [j0, j1] at this
      have hg1 : g (bW j1) = 0 := by
        simp [g, bW.coord_apply, bW.repr_self, Finsupp.single_eq_of_ne hne01]
      rw [hg1, Submodule.coe_zero] at h1
      exact h1
    have hr1 : r = 1 := by
      have hne : (bW j0).val ≠ 0 := fun h => bW.ne_zero j0 (Subtype.ext h)
      have hsub : (r - 1) • (bW j0).val = 0 := by
        rw [sub_smul, one_smul, h0_eq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    have hr0 : r = 0 := by
      have hne : (bW j1).val ≠ 0 := fun h => bW.ne_zero j1 (Subtype.ext h)
      exact (smul_eq_zero.mp h1_eq).resolve_right hne
    exact one_ne_zero (hr1.symm.trans hr0)
  -- Each W a is isomorphic to W a0 via u a a0 and u a0 a, and V = ∑ W a, so q ≤ d i0.
  have hWa_rank (a : Fin (d i0)) : finrank K (W a) = finrank K (W a0) := by
    let fwd : W a0 →ₗ[K] W a :=
      ((u a a0).comp (W a0).subtype).codRestrict (W a) fun w => ⟨u a a0 w.val, by
        have hm := hu_mul a a a a0
        rw [ite_eq_left rfl] at hm
        exact LinearMap.congr_fun hm w.val⟩
    let bwd : W a →ₗ[K] W a0 :=
      ((u a0 a).comp (W a).subtype).codRestrict (W a0) fun w => ⟨u a0 a w.val, by
        have hm := hu_mul a0 a0 a0 a
        rw [ite_eq_left rfl] at hm
        exact LinearMap.congr_fun hm w.val⟩
    have hlinv : bwd.comp fwd = LinearMap.id := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      obtain ⟨y, hy⟩ := w.property
      change u a0 a (u a a0 w.val) = w.val
      rw [← hy]
      have hm1 := hu_mul a0 a a a0
      rw [ite_eq_left rfl] at hm1
      have hm2 := hu_mul a0 a0 a0 a0
      rw [ite_eq_left rfl] at hm2
      calc
        u a0 a (u a a0 (u a0 a0 y)) = (u a0 a * u a a0) (u a0 a0 y) := rfl
        _ = u a0 a0 (u a0 a0 y) := by rw [hm1]
        _ = (u a0 a0 * u a0 a0) y := rfl
        _ = u a0 a0 y := by rw [hm2]
    have hrinv : fwd.comp bwd = LinearMap.id := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      obtain ⟨y, hy⟩ := w.property
      change u a a0 (u a0 a w.val) = w.val
      rw [← hy]
      have hm1 := hu_mul a a0 a0 a
      rw [ite_eq_left rfl] at hm1
      have hm2 := hu_mul a a a a
      rw [ite_eq_left rfl] at hm2
      calc
        u a a0 (u a0 a (u a a y)) = (u a a0 * u a0 a) (u a a y) := rfl
        _ = u a a (u a a y) := by rw [hm1]
        _ = (u a a * u a a) y := rfl
        _ = u a a y := by rw [hm2]
    exact (LinearEquiv.ofLinearMap fwd bwd hrinv hlinv).finrank_eq.symm
  have hsup : (Finset.univ : Finset (Fin (d i0))).sup W = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    have hv : v = ∑ a : Fin (d i0), u a a v := by
      have h1 := LinearMap.congr_fun hu_sum v
      simpa using h1.symm
    rw [hv]
    exact Submodule.sum_mem _ fun a _ =>
      Finset.le_sup (f := W) (Finset.mem_univ a) ⟨v, rfl⟩
  have hq_le : q ≤ d i0 := by
    have hfinV : finrank K V = q := by simp [V]
    have hfinSup : finrank K (((Finset.univ : Finset (Fin (d i0))).sup W : Submodule K V)) ≤
        ∑ a : Fin (d i0), finrank K (W a) :=
      finrank_finset_sup_le (Finset.univ : Finset (Fin (d i0))) W
    rw [hsup, finrank_top, hfinV] at hfinSup
    refine hfinSup.trans ?_
    simp_rw [hWa_rank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul_left (d i0) hW0_dim_le_one).trans_eq (mul_one _)
  -- Hence finrank K (End K V) = q^2 ≤ (d i0)^2 = finrank K E, so E = ⊤, contradiction.
  have hdimEnd : finrank K (Module.End K V) = q ^ 2 := by
    rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin, pow_two]
  have hdimE' : finrank K E = d i0 ^ 2 := by
    rw [hdimE, Finset.sum_eq_single i0]
    · rw [hD0_rank, mul_one]
    · intro j _ hji
      exact absurd (Fin.ext (by omega)) hji
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hle : finrank K (Module.End K V) ≤ finrank K E.toSubmodule := by
    rw [hdimEnd]
    change q ^ 2 ≤ finrank K E
    rw [hdimE']
    exact Nat.pow_le_pow_left hq_le 2
  have htop : E.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)
  exact hE (top_unique fun x _ => htop.ge Submodule.mem_top)

/-- Center field structure on `Subalgebra.center F A` for a simple `F`-algebra `A`,
definitionally extending the standard `CommRing` instance on the center subalgebra. -/
@[instance_reducible]
def centerFieldOfSimple {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsSimpleRing A] :
    Field (Subalgebra.center F A) :=
  { (inferInstance : CommRing (Subalgebra.center F A)) with
    exists_pair_ne := ⟨1, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩
    inv := (Subfields.centerField (F := F) (A := A)).inv
    inv_zero := (Subfields.centerField (F := F) (A := A)).inv_zero
    mul_inv_cancel := (Subfields.centerField (F := F) (A := A)).mul_inv_cancel
    nnqsmul := _
    qsmul := _ }

/-- Every finite simple `F`-algebra `A` is isomorphic over its center field
`K = Subalgebra.center F A` to a matrix algebra `Matrix (Fin q) (Fin q) K` with `0 < q`. -/
theorem simple_matrix_equiv_center {F A : Type*} [Field F] [Finite F] [Ring A] [Algebra F A]
    [Finite A] [IsSimpleRing A] :
    let K := Subalgebra.center F A
    let _ : Field K := centerFieldOfSimple
    let _ : Algebra K A := K.val.toAlgebra' fun x y => x.property.comm y
    ∃ (q : ℕ), 0 < q ∧ Nonempty (A ≃ₐ[K] Matrix (Fin q) (Fin q) K) := by
  intro K hFieldK hAlgK
  let _ : Field K := hFieldK
  let _ : Algebra K A := hAlgK
  let _ : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Module.Finite K A := Module.Finite.of_finite
  let _ : IsSemisimpleRing A :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr isArtinian_of_finite
  obtain ⟨n, D, d, hD, hA, _, hd, ⟨e⟩, _⟩ := GI.FiniteAlgebra.finite_blocks K A
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hsub : Subsingleton (Π i : Fin 0, Matrix (Fin (d i)) (Fin (d i)) (D i)) := inferInstance
    have hsubA : Subsingleton A := e.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton A
  let i₀ : Fin n := ⟨0, hn⟩
  let _ : Field (D i₀) := hD i₀
  let _ : Algebra K (D i₀) := hA i₀
  let _ : NeZero (d i₀) := hd i₀
  let proj : A →ₐ[K] Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) :=
    (Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)) i₀).comp e.toAlgHom
  have hproj_surj : Function.Surjective proj :=
    (Function.surjective_eval i₀).comp e.surjective
  have hq : 0 < d i₀ := Nat.pos_of_ne_zero (NeZero.ne (d i₀))
  have hproj_inj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {a : A | proj a = 0} (map_zero proj)
      (fun ha hb => by change proj (_ + _) = 0; rw [map_add, ha, hb, add_zero])
      (fun ha => by change proj (-_) = 0; rw [map_neg, ha, neg_zero])
      (fun {_ _} hb => by change proj (_ * _) = 0; rw [map_mul, hb, mul_zero])
      (fun {_ _} ha => by change proj (_ * _) = 0; rw [map_mul, ha, zero_mul])
    have hm (a : A) : a ∈ I ↔ proj a = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    rcases eq_bot_or_eq_top I with hbot | htop
    · have hmem : x ∈ I := (hm x).mpr hx
      rw [hbot, TwoSidedIdeal.mem_bot] at hmem
      exact hmem
    · have h1 : proj 1 = 0 := (hm 1).mp (htop.symm ▸ TwoSidedIdeal.mem_top A)
      rw [map_one] at h1
      have h00 := congrFun (congrFun h1 ⟨0, hq⟩) ⟨0, hq⟩
      simp at h00
  let e₁ : A ≃ₐ[K] Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) :=
    AlgEquiv.ofBijective proj ⟨hproj_inj, hproj_surj⟩
  have hKD_bij : Function.Bijective (Algebra.ofId K (D i₀)) := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      have hsub : algebraMap K (D i₀) (a - b) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hab
      have h1 : algebraMap K (D i₀) ((a - b) * (a - b)⁻¹) = 1 := by
        rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
      rw [map_mul, hsub, zero_mul] at h1
      exact zero_ne_one h1
    let M : Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) := Matrix.scalar (Fin (d i₀)) c
    have hMcent : M ∈ Set.center (Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀)) := by
      rw [Matrix.center_eq_range]
      exact ⟨c, rfl⟩
    let x : A := e₁.symm M
    have hxcent : x ∈ K := by
      rw [Subalgebra.mem_center_iff]
      intro y
      apply e₁.injective
      rw [map_mul, map_mul, e₁.apply_symm_apply]
      exact ((Set.mem_center_iff.mp hMcent).comm (e₁ y)).symm
    refine ⟨⟨x, hxcent⟩, ?_⟩
    have heq : e₁ (algebraMap K A ⟨x, hxcent⟩) = M := by
      change e₁ x = M
      exact e₁.apply_symm_apply M
    rw [e₁.commutes] at heq
    have h00 := congrFun (congrFun heq ⟨0, hq⟩) ⟨0, hq⟩
    simpa [M, Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one] using h00
  let eD : D i₀ ≃ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K (D i₀)) hKD_bij).symm
  let eMat : Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀) ≃ₐ[K]
      Matrix (Fin (d i₀)) (Fin (d i₀)) K :=
    AlgEquiv.ofRingEquiv (f := eD.toRingEquiv.mapMatrix) fun r => by
      ext a b
      rw [RingEquiv.mapMatrix_apply, Matrix.map_apply]
      by_cases hab : a = b
      · subst hab
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_eq]
      · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hab]
  exact ⟨d i₀, hq, ⟨e₁.trans eMat⟩⟩

/-- Semilinear image of a finite-dimensional `K`-subspace has the same `K`-dimension. -/
private theorem semilinear_image_finrank {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (σ : K ≃+* K) (f : M ≃+ M)
    (hf : ∀ (r : K) (x : M), f (r • x) = σ r • f x) (U : Submodule K M) :
    let V : Submodule K M :=
      { carrier := f '' (U : Set M)
        zero_mem' := ⟨0, U.zero_mem, map_zero f⟩
        add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, U.add_mem ha hb, map_add f a b⟩
        smul_mem' := by
          rintro r _ ⟨a, ha, rfl⟩
          exact ⟨σ.symm r • a, U.smul_mem _ ha, by rw [hf, σ.apply_symm_apply]⟩ }
    finrank K V = finrank K U := by
  intro V
  let b0 := Module.finBasis K U
  have hlin_ind : LinearIndependent K (fun i =>
      (⟨f (b0 i).val, ⟨(b0 i).val, (b0 i).property, rfl⟩⟩ : V)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : f (∑ i, σ.symm (c i) • (b0 i).val) = 0 := by
      rw [map_sum]
      have hterm (i : Fin (finrank K U)) :
          f (σ.symm (c i) • (b0 i).val) = c i • f (b0 i).val := by
        rw [hf, σ.apply_symm_apply]
      simp_rw [hterm]
      simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using congrArg Subtype.val hc
    have hzero : ∑ i, σ.symm (c i) • (b0 i) = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using
        f.injective (hsum.trans (map_zero f).symm)
    intro i
    have hci := Fintype.linearIndependent_iff.mp b0.linearIndependent _ hzero i
    exact σ.symm.map_eq_zero_iff.mp hci
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun i =>
      (⟨f (b0 i).val, ⟨(b0 i).val, (b0 i).property, rfl⟩⟩ : V)) := by
    rintro ⟨_, a, ha, rfl⟩ _
    have ha_eq : (⟨a, ha⟩ : U) = ∑ i, b0.repr ⟨a, ha⟩ i • b0 i := (b0.sum_repr ⟨a, ha⟩).symm
    have ha_val : a = ∑ i, b0.repr ⟨a, ha⟩ i • (b0 i).val := by
      have h0 := congrArg Subtype.val ha_eq
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h0
    have hmem : (⟨f a, ⟨a, ha, rfl⟩⟩ : V) =
        ∑ i, σ (b0.repr ⟨a, ha⟩ i) •
          (⟨f (b0 i).val, ⟨(b0 i).val, (b0 i).property, rfl⟩⟩ : V) := by
      apply Subtype.ext
      change f a = (∑ i, σ (b0.repr ⟨a, ha⟩ i) •
          (⟨f (b0 i).val, ⟨(b0 i).val, (b0 i).property, rfl⟩⟩ : V)).val
      simp only [Submodule.coe_sum, SetLike.val_smul]
      conv_lhs => rw [ha_val]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => hf _ _
    rw [hmem]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bImg : Basis (Fin (finrank K U)) K V := Basis.mk hlin_ind hspan
  exact (Module.finrank_eq_card_basis bImg).trans (Fintype.card_fin _)

private theorem isSemisimpleRing_of_ringEquiv {R S : Type*} [Ring R] [Ring S] [IsSemisimpleRing R]
    (e : R ≃+* S) : IsSemisimpleRing S :=
  e.isSemisimpleRing

private theorem commutant_transport_semisimple_and_ne_bot {K A : Type*} [Field K] [Finite K]
    [Ring A] [Algebra K A] [Finite A] {q : ℕ} (hq : 0 < q)
    (eMat : A ≃ₐ[K] Matrix (Fin q) (Fin q) K) (E : Subalgebra K A) [IsSemisimpleRing E]
    (hE : E ≠ ⊤) : IsSemisimpleRing (commutant E) ∧ commutant E ≠ ⊥ := by
  let φ : A ≃ₐ[K] Module.End K (Fin q → K) := eMat.trans (matrixEndEquiv q)
  let E' : Subalgebra K (Module.End K (Fin q → K)) := E.map φ.toAlgHom
  let hEquivE : E ≃+* E' :=
    { toFun := fun x => ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y => ⟨φ.symm y.val, by
        obtain ⟨x, hx, hxy⟩ := y.property
        have hEq : φ.symm y.val = x := by
          rw [← hxy]
          exact φ.symm_apply_apply x
        rwa [hEq]⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.val)
      map_mul' := fun _ _ => Subtype.ext (map_mul φ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add φ _ _) }
  have _ : IsSemisimpleRing E' := hEquivE.isSemisimpleRing
  have hE' : E' ≠ ⊤ := by
    intro htop
    apply hE
    apply top_unique
    intro a _
    have hmem : φ a ∈ E' := htop.ge Algebra.mem_top
    obtain ⟨x, hx, hxa⟩ := hmem
    exact (φ.injective hxa) ▸ hx
  have hmapC : (commutant E).map φ.toAlgHom = commutant E' := by
    ext f
    obtain ⟨a, rfl⟩ := φ.surjective f
    constructor
    · rintro ⟨a', ha', haa⟩
      have heq : a' = a := φ.injective haa
      subst heq
      rw [mem_commutant_iff]
      rintro _ ⟨e, he, rfl⟩
      change φ e * φ a' = φ a' * φ e
      rw [← map_mul, ← map_mul, mem_commutant_iff.mp ha' e he]
    · intro ha
      refine ⟨a, mem_commutant_iff.mpr fun e he => ?_, rfl⟩
      apply φ.injective
      rw [map_mul, map_mul]
      exact mem_commutant_iff.mp ha (φ e) ⟨e, he, rfl⟩
  let hEquivC : commutant E' ≃+* commutant E :=
    { toFun := fun b => ⟨φ.symm b.val, by
        have hb : b.val ∈ (commutant E).map φ.toAlgHom := hmapC.symm ▸ b.property
        obtain ⟨a, ha, hab⟩ := hb
        have hEq : φ.symm b.val = a := by
          rw [← hab]
          exact φ.symm_apply_apply a
        rwa [hEq]⟩
      invFun := fun a => ⟨φ a.val, hmapC ▸ ⟨a.val, a.property, rfl⟩⟩
      left_inv := fun b => Subtype.ext (φ.apply_symm_apply b.val)
      right_inv := fun a => Subtype.ext (φ.symm_apply_apply a.val)
      map_mul' := fun _ _ => Subtype.ext (map_mul φ.symm _ _)
      map_add' := fun _ _ => Subtype.ext (map_add φ.symm _ _) }
  refine ⟨?_, ?_⟩
  · have _ : IsSemisimpleRing (commutant E') := commutant_end_isSemisimple E'
    exact isSemisimpleRing_of_ringEquiv (R := commutant E') (S := commutant E)
      { toFun := hEquivC.toFun
        invFun := hEquivC.invFun
        left_inv := hEquivC.left_inv
        right_inv := hEquivC.right_inv
        map_mul' := hEquivC.map_mul'
        map_add' := hEquivC.map_add' }
  · intro hbot
    apply commutant_end_ne_bot hq E' hE'
    apply bot_unique
    intro f hf
    have ha : φ.symm f ∈ commutant E := (hEquivC ⟨f, hf⟩).property
    rw [hbot] at ha
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp ha
    have hf' : f = algebraMap K (Module.End K (Fin q → K)) r := by
      rw [← φ.apply_symm_apply f, ← hr, φ.commutes]
    exact hf' ▸ (⊥ : Subalgebra K (Module.End K (Fin q → K))).algebraMap_mem r

/-- For a finite simple `F`-algebra `A` with center field `K` and a proper
semisimple `K`-subalgebra `E < A`, the commutant `commutant E` is semisimple
and strictly contains the center scalars `⊥`. -/
theorem commutant_semisimple_and_ne_bot {F A : Type*} [Field F] [Finite F]
    [Ring A] [Algebra F A] [Finite A] [IsSimpleRing A] :
    let K := Subalgebra.center F A
    let _ : Field K := centerFieldOfSimple
    let _ : Algebra K A := K.val.toAlgebra' fun x y => x.property.comm y
    ∀ (E : Subalgebra K A), [IsSemisimpleRing E] → E ≠ ⊤ →
      IsSemisimpleRing (commutant E) ∧ commutant E ≠ ⊥ := by
  intro K hFieldK hAlgK E hSemiE hE
  let _ : Field K := hFieldK
  let _ : Algebra K A := hAlgK
  let _ : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  obtain ⟨q, hq, ⟨eMat⟩⟩ := simple_matrix_equiv_center (F := F) (A := A)
  exact commutant_transport_semisimple_and_ne_bot hq eMat E hE

end CommutantAlgebra

/-! ## Section 3: Genuine stabilizer action on commutants and small invariant subspace -/

section StabilizerEscape

variable {F G I Z : Type} [Field F] [Finite F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    [∀ i, IsSimpleRing (C i)]

/-- Lift a subalgebra containing the center of `A` to a subalgebra over the
center field `Subalgebra.center F A`. -/
def subOverCenter {A : Type*} [Ring A] [Algebra F A] [IsSimpleRing A]
    (E : Subalgebra F A) (hZ : Subalgebra.center F A ≤ E) :
    let K := Subalgebra.center F A
    let _ : Field K := centerFieldOfSimple
    let _ : Algebra K A := K.val.toAlgebra' fun x y => x.property.comm y
    Subalgebra K A :=
  let K := Subalgebra.center F A
  let _ : Field K := centerFieldOfSimple
  let _ : Algebra K A := K.val.toAlgebra' fun x y => x.property.comm y
  { toSubsemiring := E.toSubsemiring
    algebraMap_mem' := fun r => hZ r.property }

omit [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)] in
/-- Identity pullback in any `Motion` is conjugated to the identity by `M.unit i`. -/
theorem motion_unit_conj_pull_one (M : Motion F ρ C) (i : I) (x : C i) :
    (M.unit i).val * M.pull (ρ.act_one i) x * ((M.unit i)⁻¹).val = x := by
  have hc := M.pull_comp (ρ.act_one i) (ρ.act_one i) x
  have hid := M.identity i
  have htw : (M.twist (ρ.act_one i) (ρ.act_one i)).val =
      M.pull (ρ.act_one i) ((M.unit i)⁻¹).val := by
    have h1 : M.twist (ρ.act_one i) (ρ.act_one i) =
        (Units.map (M.pull (ρ.act_one i)).toMonoidHom (M.unit i))⁻¹ :=
      eq_inv_of_mul_eq_one_right hid
    rw [h1, ← map_inv]
    rfl
  have hp : M.pull (ρ.act_one i) (M.pull (ρ.act_one i) x * ((M.unit i)⁻¹).val) =
      M.pull (ρ.act_one i) (((M.unit i)⁻¹).val * x) := by
    rw [map_mul, map_mul, ← htw]
    have heq : M.pull (chain (ρ.act_one i) (ρ.act_one i)) x = M.pull (ρ.act_one i) x := by
      have h11 : ∀ {g₁ g₂ : G} (_ : g₁ = g₂) (p₁ : ρ.act i g₁ = i) (p₂ : ρ.act i g₂ = i),
          M.pull p₁ x = M.pull p₂ x := by
        rintro _ _ rfl _ _
        rfl
      exact h11 (one_mul 1) _ _
    rw [heq] at hc
    exact hc
  have hres := (M.pull (ρ.act_one i)).injective hp
  calc
    (M.unit i).val * M.pull (ρ.act_one i) x * ((M.unit i)⁻¹).val
        = (M.unit i).val * (M.pull (ρ.act_one i) x * ((M.unit i)⁻¹).val) := mul_assoc _ _ _
    _ = (M.unit i).val * (((M.unit i)⁻¹).val * x) := by rw [hres]
    _ = x := by rw [← mul_assoc, Units.mul_inv, one_mul]

/-- The genuine left homomorphism of the stabilizer of `z` on the commutant of
`D.K z` inside `C (c z)`, defined by `h ↦ stepEquiv D z h.val`. -/
def stabCommutantAction {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (hlin : ∀ z, Subalgebra.center F (C (c z)) ≤ D.K z) (z : Z) :
    let K := Subalgebra.center F (C (c z))
    let _ : Field K := centerFieldOfSimple
    let _ : Algebra K (C (c z)) := K.val.toAlgebra' fun x y => x.property.comm y
    σ.stabilizer z →* (commutant (subOverCenter (D.K z) (hlin z)) ≃+*
      commutant (subOverCenter (D.K z) (hlin z))) := by
  intro K hFieldK hAlgK
  let _ : Field K := hFieldK
  let _ : Algebra K (C (c z)) := hAlgK
  let E := subOverCenter (D.K z) (hlin z)
  let Comm := commutant E
  -- Step equivalence on C (c z) for h ∈ σ.stabilizer z.
  let α (h : σ.stabilizer z) : C (c z) ≃ₐ[F] C (c z) :=
    (eqAlg (F := F) (congrArg c ((σ.mem_stabilizer z h.val).mp h.property).symm)).trans
      (stepEquiv D z h.val)
  have hα_apply (h : σ.stabilizer z) (x : C (c z)) :
      α h x = (D.U z h.val).val *
        M.pull (show ρ.act (c z) h.val = c z by
          rw [D.step z h.val, (σ.mem_stabilizer z h.val).mp h.property]) x *
        ((D.U z h.val)⁻¹).val := by
    have hact : σ.act z h.val = z := (σ.mem_stabilizer z h.val).mp h.property
    change (D.U z h.val).val *
      M.pull (D.step z h.val) (eqAlg (F := F) (congrArg c hact.symm) x) *
      ((D.U z h.val)⁻¹).val = _
    have hpull := Synchronization.eqAlg_pull (F := F) M rfl (congrArg c hact.symm)
      (show ρ.act (c z) h.val = c z by rw [D.step z h.val, hact]) x
    change M.pull (show ρ.act (c z) h.val = c z by rw [D.step z h.val, hact]) x =
      M.pull (D.step z h.val) (eqAlg (F := F) (congrArg c hact.symm) x) at hpull
    rw [← hpull]
  have hα_K (h : σ.stabilizer z) (x : C (c z)) : x ∈ D.K z ↔ α h x ∈ D.K z := by
    have hact : σ.act z h.val = z := (σ.mem_stabilizer z h.val).mp h.property
    have hnorm := D.normal z h.val (eqAlg (F := F) (congrArg c hact.symm) x)
    have hmem : eqAlg (F := F) (congrArg c hact.symm) x ∈ D.K (σ.act z h.val) ↔ x ∈ D.K z := by
      have hgen : ∀ {z₁ : Z} (ez : z₁ = z),
          eqAlg (F := F) (C := C) (congrArg c ez.symm) x ∈ D.K z₁ ↔ x ∈ D.K z := by
        rintro _ rfl
        rfl
      exact hgen hact
    exact hmem.symm.trans hnorm
  have hα_comm (h : σ.stabilizer z) (x : C (c z)) : x ∈ Comm ↔ α h x ∈ Comm := by
    simp only [Comm, mem_commutant_iff]
    constructor
    · intro hx e he
      obtain ⟨e', rfl⟩ := (α h).surjective e
      have he' : e' ∈ E := (hα_K h e').mpr he
      rw [← map_mul, ← map_mul, hx e' he']
    · intro hx e he
      apply (α h).injective
      rw [map_mul, map_mul]
      exact hx (α h e) ((hα_K h e).mp he)
  let equiv (h : σ.stabilizer z) : Comm ≃+* Comm :=
    { toFun := fun x => ⟨α h x.val, (hα_comm h x.val).mp x.property⟩
      invFun := fun y => ⟨(α h).symm y.val, (hα_comm h ((α h).symm y.val)).mpr (by
        rw [(α h).apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext ((α h).symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((α h).apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (map_mul (α h) x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add (α h) x.val y.val) }
  refine
    { toFun := equiv
      map_one' := by
        ext x
        change α 1 x.val = x.val
        rw [hα_apply 1 x.val]
        let q : (C (c z))ˣ := D.U z 1 * (M.unit (c z))⁻¹
        have hqK : q.val ∈ D.K z := by
          have hinv := Projection.inverse_mem (D.K z) (D.identity z)
          have heq : ((M.unit (c z) * (D.U z 1)⁻¹)⁻¹).val = q.val := by
            simp [q, mul_inv_rev]
          rwa [heq] at hinv
        have hcomm : q.val * x.val = x.val * q.val :=
          mem_commutant_iff.mp x.property q.val hqK
        have hU1 : (D.U z 1).val = q.val * (M.unit (c z)).val := by
          simp [q, mul_assoc]
        have hU1inv : ((D.U z 1)⁻¹).val = ((M.unit (c z))⁻¹).val * (q⁻¹).val := by
          have : (D.U z 1)⁻¹ = (M.unit (c z))⁻¹ * q⁻¹ := by simp [q, mul_inv_rev]
          rw [this, Units.val_mul]
        calc
          (D.U z 1).val * M.pull (ρ.act_one (c z)) x.val * ((D.U z 1)⁻¹).val
              = q.val * ((M.unit (c z)).val * M.pull (ρ.act_one (c z)) x.val *
                  ((M.unit (c z))⁻¹).val) * (q⁻¹).val := by
                rw [hU1, hU1inv]; simp only [mul_assoc]
          _ = q.val * x.val * (q⁻¹).val := by rw [motion_unit_conj_pull_one M (c z) x.val]
          _ = x.val * q.val * (q⁻¹).val := by rw [hcomm]
          _ = x.val := by rw [mul_assoc, Units.mul_inv, mul_one]
      map_mul' := fun g h => by
        ext x
        change α (g * h) x.val = α g (α h x.val)
        have hg : σ.act z g.val = z := (σ.mem_stabilizer z g.val).mp g.property
        have hh : σ.act z h.val = z := (σ.mem_stabilizer z h.val).mp h.property
        have hgh : σ.act z (g.val * h.val) = z := (σ.mem_stabilizer z _).mp (g * h).property
        have pg : ρ.act (c z) g.val = c z := by rw [D.step z g.val, hg]
        have ph : ρ.act (c z) h.val = c z := by rw [D.step z h.val, hh]
        have pgh : ρ.act (c z) (g.val * h.val) = c z := by rw [D.step z (g.val * h.val), hgh]
        have hprod : (M.mul pg ph (D.U z g.val) (D.U z h.val) * (D.U z (g.val * h.val))⁻¹).val ∈ D.K z := by
          have hp0 := D.product z g.val h.val
          have hcast : ∀ {z₁ : Z} (ez : z₁ = z) (p₁ : ρ.act (c z) g.val = c z₁)
              (p₂ : ρ.act (c z₁) h.val = c (σ.act z₁ h.val)),
              (M.mul p₁ p₂ (D.U z g.val) (D.U z₁ h.val) *
                (D.U z (g.val * h.val))⁻¹).val ∈ D.K z →
              (M.mul pg ph (D.U z g.val) (D.U z h.val) *
                (D.U z (g.val * h.val))⁻¹).val ∈ D.K z := by
            rintro _ rfl p₁ p₂ h0
            rw [M.mul_end p₁ p₂ ph] at h0
            exact h0
          exact hcast hg (D.step z g.val) (D.step (σ.act z g.val) h.val) hp0
        let q : (C (c z))ˣ := M.mul pg ph (D.U z g.val) (D.U z h.val) * (D.U z (g.val * h.val))⁻¹
        have hcomm : q.val * α (g * h) x.val = α (g * h) x.val * q.val :=
          mem_commutant_iff.mp ((hα_comm (g * h) x.val).mp x.property) q.val hprod
        have hM_eq : (M.mul pg ph (D.U z g.val) (D.U z h.val)).val =
            q.val * (D.U z (g.val * h.val)).val := by
          simp [q, mul_assoc]
        have hMinv_eq : ((M.mul pg ph (D.U z g.val) (D.U z h.val))⁻¹).val =
            ((D.U z (g.val * h.val))⁻¹).val * (q⁻¹).val := by
          have : (M.mul pg ph (D.U z g.val) (D.U z h.val))⁻¹ =
              (D.U z (g.val * h.val))⁻¹ * q⁻¹ := by simp [q, mul_inv_rev]
          rw [this, Units.val_mul]
        have hcomp : α g (α h x.val) =
            (M.mul pg ph (D.U z g.val) (D.U z h.val)).val * M.pull pgh x.val *
              ((M.mul pg ph (D.U z g.val) (D.U z h.val))⁻¹).val := by
          rw [hα_apply g, hα_apply h, map_mul, map_mul]
          have htw := M.pull_comp pg ph x.val
          have htw' : M.pull pg (M.pull ph x.val) =
              (M.twist pg ph).val * M.pull pgh x.val * ((M.twist pg ph)⁻¹).val := by
            have := congrArg (· * ((M.twist pg ph)⁻¹).val) htw
            simpa only [mul_assoc, Units.mul_inv, mul_one] using this
          rw [htw']
          simp only [Motion.mul, Units.val_mul, mul_inv_rev, mul_assoc, Motion.send_val,
            ← map_inv (M.send pg)]
        rw [hcomp, hM_eq, hMinv_eq]
        symm
        calc
          q.val * (D.U z (g.val * h.val)).val * M.pull pgh x.val *
              (((D.U z (g.val * h.val))⁻¹).val * (q⁻¹).val)
              = q.val * ((D.U z (g.val * h.val)).val * M.pull pgh x.val *
                  ((D.U z (g.val * h.val))⁻¹).val) * (q⁻¹).val := by simp only [mul_assoc]
          _ = q.val * α (g * h) x.val * (q⁻¹).val := by
            have hgh_apply : (D.U z (g.val * h.val)).val * M.pull pgh x.val *
                ((D.U z (g.val * h.val))⁻¹).val = α (g * h) x.val :=
              (hα_apply (g * h) x.val).symm
            rw [hgh_apply]
          _ = α (g * h) x.val * q.val * (q⁻¹).val := by rw [hcomm]
          _ = α (g * h) x.val := by rw [mul_assoc, Units.mul_inv, mul_one] }

/-- Restriction of the motion pullback on `σ.stabilizer z` to the center field
`Subalgebra.center F (C (c z))` is a genuine group homomorphism. -/
def centerMotionHom {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (z : Z) :
    let K := Subalgebra.center F (C (c z))
    let _ : Field K := centerFieldOfSimple
    σ.stabilizer z →* (K ≃+* K) := by
  intro K hFieldK
  let _ : Field K := hFieldK
  let p (h : σ.stabilizer z) : ρ.act (c z) h.val = c z := by
    rw [D.step z h.val, (σ.mem_stabilizer z h.val).mp h.property]
  let equiv (h : σ.stabilizer z) : K ≃+* K :=
    { toFun := fun r => ⟨M.pull (p h) r.val, (mem_center_map_iff (M.pull (p h)) r.val).mpr r.property⟩
      invFun := fun r => ⟨(M.pull (p h)).symm r.val,
        (mem_center_map_iff (M.pull (p h)).symm r.val).mpr r.property⟩
      left_inv := fun r => Subtype.ext ((M.pull (p h)).symm_apply_apply r.val)
      right_inv := fun r => Subtype.ext ((M.pull (p h)).apply_symm_apply r.val)
      map_mul' := fun _ _ => Subtype.ext (map_mul (M.pull (p h)) _ _)
      map_add' := fun _ _ => Subtype.ext (map_add (M.pull (p h)) _ _) }
  refine
    { toFun := equiv
      map_one' := by
        ext r
        change M.pull (p 1) r.val = r.val
        have h1 := motion_unit_conj_pull_one M (c z) r.val
        have hcent : M.pull (p 1) r.val ∈ Subalgebra.center F (C (c z)) :=
          (mem_center_map_iff (M.pull (p 1)) r.val).mpr r.property
        have hcomm : (M.unit (c z)).val * M.pull (p 1) r.val =
            M.pull (p 1) r.val * (M.unit (c z)).val :=
          (Subalgebra.mem_center_iff (R := F)).mp hcent (M.unit (c z)).val
        rw [hcomm, mul_assoc, Units.mul_inv, mul_one] at h1
        exact h1
      map_mul' := fun g h => by
        ext r
        change M.pull (p (g * h)) r.val = M.pull (p g) (M.pull (p h) r.val)
        have htw := M.pull_comp (p g) (p h) r.val
        have hcent : M.pull (p (g * h)) r.val ∈ Subalgebra.center F (C (c z)) :=
          (mem_center_map_iff (M.pull (p (g * h))) r.val).mpr r.property
        have hcomm : (M.twist (p g) (p h)).val * M.pull (p (g * h)) r.val =
            M.pull (p (g * h)) r.val * (M.twist (p g) (p h)).val :=
          (Subalgebra.mem_center_iff (R := F)).mp hcent (M.twist (p g) (p h)).val
        have htw' : M.pull (p g) (M.pull (p h) r.val) * (M.twist (p g) (p h)).val =
            M.pull (p (g * h)) r.val * (M.twist (p g) (p h)).val := htw.trans hcomm
        exact ((M.twist (p g) (p h)).mul_left_inj.mp htw').symm }

omit [Finite F] in
theorem stabCommutantAction_smul {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (hlin : ∀ z, Subalgebra.center F (C (c z)) ≤ D.K z) (z : Z) :
    let K := Subalgebra.center F (C (c z))
    let _ : Field K := centerFieldOfSimple
    let _ : Algebra K (C (c z)) := K.val.toAlgebra' fun x y => x.property.comm y
    ∀ (h : σ.stabilizer z) (r : K) (x : commutant (subOverCenter (D.K z) (hlin z))),
      stabCommutantAction D hlin z h (r • x) =
        centerMotionHom D z h r • stabCommutantAction D hlin z h x := by
  intro K hFieldK hAlgK h r x
  let _ : Field K := hFieldK
  let _ : Algebra K (C (c z)) := hAlgK
  apply Subtype.ext
  have hact : σ.act z h.val = z := (σ.mem_stabilizer z h.val).mp h.property
  have hp : ρ.act (c z) h.val = c z := by rw [D.step z h.val, hact]
  have hsmul : ∀ (a : K) (b : C (c z)), a • b = a.val * b := fun _ _ => rfl
  change (D.U z h.val).val * M.pull (D.step z h.val)
      (eqAlg (F := F) (congrArg c hact.symm) (r.val * x.val)) * ((D.U z h.val)⁻¹).val =
    (M.pull hp r.val) *
      ((D.U z h.val).val * M.pull (D.step z h.val)
        (eqAlg (F := F) (congrArg c hact.symm) x.val) * ((D.U z h.val)⁻¹).val)
  have hpull : ∀ y : C (c z),
      M.pull (D.step z h.val) (eqAlg (F := F) (congrArg c hact.symm) y) = M.pull hp y := by
    intro y
    have h0 := Synchronization.eqAlg_pull (F := F) M rfl (congrArg c hact.symm) hp y
    change M.pull hp y = M.pull (D.step z h.val) (eqAlg (F := F) (congrArg c hact.symm) y) at h0
    exact h0.symm
  rw [hpull, hpull, map_mul]
  have hcent : M.pull hp r.val ∈ Subalgebra.center F (C (c z)) :=
    (mem_center_map_iff (M.pull hp) r.val).mpr r.property
  have hcomm : (D.U z h.val).val * M.pull hp r.val = M.pull hp r.val * (D.U z h.val).val :=
    (Subalgebra.mem_center_iff (R := F)).mp hcent (D.U z h.val).val
  simp only [← mul_assoc, hcomm]

/-- Span coset translates of an `L`-invariant subspace `T₀` under a semilinear
group action `α` whose field-motion kernel `L = φ.ker` has bounded index. -/
private theorem exists_semilinear_coset_span {K H Comm : Type*} [Field K] [Group H] [Finite H]
    [Ring Comm] [Algebra K Comm] [Finite Comm]
    (φ : H →* (K ≃+* K)) (α : H →* (Comm ≃+* Comm))
    (hsmul : ∀ (h : H) (r : K) (x : Comm), α h (r • x) = φ h r • α h x)
    (T₀ : Submodule K Comm) (h1T₀ : 1 ∈ T₀)
    (hnotBot : ¬ T₀ ≤ (⊥ : Subalgebra K Comm).toSubmodule)
    (hL_inv : ∀ (l : φ.ker) (x : Comm), x ∈ T₀ → α l.val x ∈ T₀)
    {s : ℕ} (hL_idx : φ.ker.index ≤ 2 ^ (2 * s))
    (hrankT₀ : finrank K T₀ ≤ 2 ^ (8003 * s) + 1) :
    ∃ T : Submodule K Comm,
      1 ∈ T ∧
      ¬ T ≤ (⊥ : Subalgebra K Comm).toSubmodule ∧
      (∀ (h : H) (x : Comm), x ∈ T → α h x ∈ T) ∧
      finrank K T ≤ 2 ^ (8005 * s + 1) := by
  let L : Subgroup H := φ.ker
  let _ : Fintype (H ⧸ L) := Fintype.ofFinite _
  let _ : Module.Finite K Comm := Module.Finite.of_finite
  let img (h : H) : Submodule K Comm :=
    { carrier := α h '' (T₀ : Set Comm)
      zero_mem' := ⟨0, T₀.zero_mem, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, T₀.add_mem ha hb, map_add _ a b⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, rfl⟩
        refine ⟨(φ h).symm r • a, T₀.smul_mem _ ha, ?_⟩
        rw [hsmul, (φ h).apply_symm_apply] }
  let T : Submodule K Comm := ⨆ q : H ⧸ L, img q.out
  have himg_eq (h : H) : img h = img (QuotientGroup.mk (s := L) h).out := by
    let q : H ⧸ L := QuotientGroup.mk h
    have hl : q.out⁻¹ * h ∈ L := QuotientGroup.eq.mp (Quotient.out_eq q)
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨α (q.out⁻¹ * h) a, hL_inv ⟨_, hl⟩ a ha, ?_⟩
      have hmul : α (q.out * (q.out⁻¹ * h)) a = α q.out (α (q.out⁻¹ * h) a) := by
        rw [map_mul]; rfl
      rw [← hmul, mul_inv_cancel_left]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨α (q.out⁻¹ * h)⁻¹ a, hL_inv ⟨_, L.inv_mem hl⟩ a ha, ?_⟩
      have hmul : α (h * (q.out⁻¹ * h)⁻¹) a = α h (α (q.out⁻¹ * h)⁻¹ a) := by
        rw [map_mul]; rfl
      rw [← hmul, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hT₀_le : T₀ ≤ T := by
    have h1 : img 1 = T₀ := by
      ext y
      change y ∈ α 1 '' (T₀ : Set Comm) ↔ y ∈ T₀
      rw [map_one]
      simp
    rw [← h1, himg_eq 1]
    exact le_iSup (fun q : H ⧸ L => img q.out) (QuotientGroup.mk 1)
  have himg_rank (h : H) : finrank K (img h) = finrank K T₀ :=
    semilinear_image_finrank (φ h) (α h).toAddEquiv (hsmul h) T₀
  refine ⟨T, hT₀_le h1T₀, fun hle => hnotBot (hT₀_le.trans hle), ?_, ?_⟩
  · intro h x hx
    let preT : Submodule K Comm :=
      { carrier := {y | α h y ∈ T}
        zero_mem' := by change α h 0 ∈ T; rw [(α h).map_zero]; exact T.zero_mem
        add_mem' := fun {a b} ha hb => by
          change α h (a + b) ∈ T; rw [(α h).map_add]; exact T.add_mem ha hb
        smul_mem' := fun r a ha => by
          change α h (r • a) ∈ T; rw [hsmul]; exact T.smul_mem _ ha }
    have hle : T ≤ preT := by
      refine iSup_le fun q => ?_
      rintro _ ⟨a, ha, rfl⟩
      change α h (α q.out a) ∈ T
      have hmul : α (h * q.out) a = α h (α q.out a) := by rw [map_mul]; rfl
      rw [← hmul]
      have hmem : α (h * q.out) a ∈ img (h * q.out) := ⟨a, ha, rfl⟩
      rw [himg_eq (h * q.out)] at hmem
      exact le_iSup (fun q' : H ⧸ L => img q'.out) (QuotientGroup.mk (h * q.out)) hmem
    exact hle hx
  · have hfinT : finrank K T ≤ ∑ q : H ⧸ L, finrank K (img q.out) := by
      have hEq : T = (Finset.univ : Finset (H ⧸ L)).sup (fun q => img q.out) := by
        simp [T, Finset.sup_eq_iSup]
      rw [hEq]
      exact finrank_finset_sup_le (Finset.univ : Finset (H ⧸ L)) (fun q => img q.out)
    refine hfinT.trans ?_
    simp_rw [himg_rank, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    have h1 : 2 ^ (8003 * s) + 1 ≤ 2 ^ (8003 * s + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add_left (Nat.one_le_two_pow) _
    refine (Nat.mul_le_mul hL_idx (hrankT₀.trans h1)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Existence of a small stabilizer-invariant `K`-subspace `T_z ⊆ commutant (D.K z)`
containing `1` and a nonscalar, with `finrank K T_z ≤ 2 ^ (8005 * s + 1)`. -/
theorem exists_small_commutant_subspace {X : Type} [Fintype X] [DecidableEq X]
    (π : G →* Perm X) (hinj : Function.Injective π)
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (hlin : ∀ z, Subalgebra.center F (C (c z)) ≤ D.K z) (z : Z)
    [IsSemisimpleRing (D.K z)] :
    let K := Subalgebra.center F (C (c z))
    let _ : Field K := centerFieldOfSimple
    let _ : Algebra K (C (c z)) := K.val.toAlgebra' fun x y => x.property.comm y
    ∃ T : Submodule K (commutant (subOverCenter (D.K z) (hlin z))),
      1 ∈ T ∧
      ¬ T ≤ (⊥ : Subalgebra K (commutant (subOverCenter (D.K z) (hlin z)))).toSubmodule ∧
      (∀ (h : σ.stabilizer z) (x : commutant (subOverCenter (D.K z) (hlin z))),
        x ∈ T → stabCommutantAction D hlin z h x ∈ T) ∧
      finrank K T ≤ 2 ^ (8005 * Fintype.card X + 1) := by
  intro K hFieldK hAlgK
  let _ : Field K := hFieldK
  let _ : Algebra K (C (c z)) := hAlgK
  let _ : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  let E := subOverCenter (D.K z) (hlin z)
  let Comm := commutant E
  have hSemiE : IsSemisimpleRing E := by
    let eqE : D.K z ≃+* E :=
      { toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact eqE.isSemisimpleRing
  have hE_proper : E ≠ ⊤ := by
    intro htop
    apply D.proper z
    apply top_unique
    intro a _
    exact htop.ge Algebra.mem_top
  obtain ⟨hSemiComm, hComm_ne_bot⟩ :=
    commutant_semisimple_and_ne_bot (F := F) (A := C (c z)) E hE_proper
  let _ : IsSemisimpleRing Comm := hSemiComm
  let _ : Finite Comm := Finite.of_injective Subtype.val Subtype.val_injective
  -- Field-motion kernel L ≤ σ.stabilizer z has index ≤ 2^(2*s).
  let φ := centerMotionHom D z
  let L : Subgroup (σ.stabilizer z) := φ.ker
  let πH : σ.stabilizer z →* Perm X := π.comp (σ.stabilizer z).subtype
  have hπH : Function.Injective πH := hinj.comp (σ.stabilizer z).subtype_injective
  have hL_idx : L.index ≤ 2 ^ (2 * Fintype.card X) := ker_ringEquiv_index_le πH hπH φ
  -- On L, stabCommutantAction is K-algebra linear.
  let ρL : L →* (Comm ≃ₐ[K] Comm) :=
    { toFun := fun l =>
        AlgEquiv.ofRingEquiv (f := stabCommutantAction D hlin z l.val) fun r => by
          have hl : φ l.val = 1 := l.property
          have hsmul := stabCommutantAction_smul D hlin z l.val r 1
          rw [hl, map_one] at hsmul
          change stabCommutantAction D hlin z l.val (algebraMap K Comm r) = algebraMap K Comm r
          rw [Algebra.algebraMap_eq_smul_one, hsmul]
          rfl
      map_one' := by
        ext x
        change (stabCommutantAction D hlin z 1 x).val = x.val
        rw [map_one]
        rfl
      map_mul' := fun a b => by
        ext x
        change (stabCommutantAction D hlin z (a.val * b.val) x).val =
          (stabCommutantAction D hlin z a.val (stabCommutantAction D hlin z b.val x)).val
        rw [map_mul]
        rfl }
  have hbot_ne_top : (⊥ : Subalgebra K Comm) ≠ ⊤ := by
    intro htop
    apply hComm_ne_bot
    apply bot_unique
    intro a ha
    have hmem : (⟨a, ha⟩ : Comm) ∈ (⊥ : Subalgebra K Comm) := htop.ge Algebra.mem_top
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
    have ha_eq : a = algebraMap K (C (c z)) r := (congrArg Subtype.val hr).symm
    exact ha_eq ▸ (⊥ : Subalgebra K (C (c z))).algebraMap_mem r
  obtain ⟨T₀, h1T₀, hnotBot, hL_inv, hrankT₀⟩ :=
    Escape.exists_small (π.comp ((σ.stabilizer z).subtype.comp L.subtype))
      ρL (⊥ : Subalgebra K Comm)
      (hinj.comp ((σ.stabilizer z).subtype_injective.comp L.subtype_injective)) hbot_ne_top
  -- finrank K (⊥ : Subalgebra K Comm) = 1.
  have hfinBot : finrank K (⊥ : Subalgebra K Comm) = 1 := by
    have h1ne : (1 : Comm) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    have hbotSpan : (⊥ : Subalgebra K Comm).toSubmodule = Submodule.span K {(1 : Comm)} := by
      ext x
      rw [Subalgebra.mem_toSubmodule, Algebra.mem_bot, Submodule.mem_span_singleton]
      exact exists_congr fun r => by rw [Algebra.algebraMap_eq_smul_one]
    change finrank K (⊥ : Subalgebra K Comm).toSubmodule = 1
    rw [hbotSpan, finrank_span_singleton h1ne]
  rw [hfinBot, Escape.bound, one_pow, mul_one] at hrankT₀
  -- Span all stabilizer translates of T₀ over K via the abstract helper.
  let _ : Finite (σ.stabilizer z) := Finite.of_injective πH hπH
  exact exists_semilinear_coset_span φ (stabCommutantAction D hlin z)
    (stabCommutantAction_smul D hlin z) T₀ h1T₀ hnotBot hL_inv hL_idx hrankT₀

end StabilizerEscape

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
