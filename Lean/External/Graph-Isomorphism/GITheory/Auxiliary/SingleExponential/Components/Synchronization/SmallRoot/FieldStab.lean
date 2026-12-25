module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Commutant

@[expose] public section

/-!
# Center stabilizers with trivial field motion

On the centers of the corner rings the pullbacks of a motion compose
genuinely. The elements fixing a center and its center field form a
subgroup of bounded index in the center stabilizer, and conjugation
carries it to its counterpart at the moved center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.FiniteAlgebra Module Equiv

variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (M : Motion F ρ C)

/-- The pullback depends only on the group element. -/
theorem pull_congr {i j : I} {g h : G} (e : g = h) (p : ρ.act i g = j) (q : ρ.act i h = j)
    (x : C j) : M.pull p x = M.pull q x := by
  subst e
  rfl

/-- Pullbacks compose genuinely on central elements. -/
theorem pull_chain_center {i j k : I} {g h : G} (p : ρ.act i g = j) (q : ρ.act j h = k)
    {r : C k} (hr : r ∈ Subalgebra.center F (C k)) :
    M.pull (chain p q) r = M.pull p (M.pull q r) := by
  have htw := M.pull_comp p q r
  have hcent : M.pull (chain p q) r ∈ Subalgebra.center F (C i) :=
    (mem_center_map_iff (M.pull (chain p q)).symm (M.pull (chain p q) r)).mp (by
      rw [AlgEquiv.symm_apply_apply]
      exact hr)
  have hcomm : (M.twist p q).val * M.pull (chain p q) r =
      M.pull (chain p q) r * (M.twist p q).val :=
    (Subalgebra.mem_center_iff (R := F)).mp hcent (M.twist p q).val
  exact ((M.twist p q).mul_left_inj.mp (htw.trans hcomm)).symm

/-- The identity pullback fixes central elements. -/
theorem pull_one_center (i : I) {r : C i} (hr : r ∈ Subalgebra.center F (C i)) :
    M.pull (ρ.act_one i) r = r := by
  have hc := M.pull_comp (ρ.act_one i) (ρ.act_one i) r
  have e := pull_chain_center M (ρ.act_one i) (ρ.act_one i) hr
  have e' : M.pull (chain (ρ.act_one i) (ρ.act_one i)) r = M.pull (ρ.act_one i) r :=
    pull_congr M (one_mul 1) _ _ r
  rw [e'] at e
  exact ((M.pull (ρ.act_one i)).injective e).symm

theorem pull_center_mem {i j : I} {g : G} (p : ρ.act i g = j) {r : C j}
    (hr : r ∈ Subalgebra.center F (C j)) : M.pull p r ∈ Subalgebra.center F (C i) :=
  (mem_center_map_iff (M.pull p).symm (M.pull p r)).mp (by
    rw [AlgEquiv.symm_apply_apply]
    exact hr)

/-- The elements fixing a center and its center field. -/
def fieldStab (i : I) : Subgroup G where
  carrier := {g | ∃ p : ρ.act i g = i, ∀ r ∈ Subalgebra.center F (C i), M.pull p r = r}
  one_mem' := ⟨ρ.act_one i, fun _ hr => pull_one_center M i hr⟩
  mul_mem' := by
    rintro g h ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨chain p q, fun r hr => ?_⟩
    rw [pull_chain_center M p q hr, hq r hr, hp r hr]
  inv_mem' := by
    rintro g ⟨p, hp⟩
    have q : ρ.act i g⁻¹ = i := by
      have h := ρ.act_inv i g
      rwa [p] at h
    refine ⟨q, fun r hr => ?_⟩
    have e := pull_chain_center M p q hr
    have e' : M.pull (chain p q) r = M.pull (ρ.act_one i) r :=
      pull_congr M (mul_inv_cancel g) _ _ r
    rw [e', pull_one_center M i hr] at e
    apply (M.pull p).injective
    rw [← e]
    exact (hp r hr).symm

theorem mem_fieldStab (i : I) (g : G) :
    g ∈ fieldStab M i ↔
      ∃ p : ρ.act i g = i, ∀ r ∈ Subalgebra.center F (C i), M.pull p r = r := Iff.rfl

theorem fieldStab_le (i : I) : fieldStab M i ≤ ρ.stabilizer i :=
  fun _ ⟨p, _⟩ => p

/-- Conjugation carries the field stabilizer to the one at the moved center. -/
theorem fieldStab_conj (i : I) (g : G) {h : G} (hh : h ∈ fieldStab M i) :
    g⁻¹ * h * g ∈ fieldStab M (ρ.act i g) := by
  obtain ⟨p, hp⟩ := hh
  have a : ρ.act i g = ρ.act i g := rfl
  have b : ρ.act (ρ.act i g) g⁻¹ = i := ρ.act_inv i g
  refine ⟨chain (chain b p) a, fun r hr => ?_⟩
  rw [pull_chain_center M (chain b p) a hr,
    pull_chain_center M b p (pull_center_mem M a hr), hp _ (pull_center_mem M a hr),
    ← pull_chain_center M b a hr]
  have e : M.pull (chain b a) r = M.pull (ρ.act_one (ρ.act i g)) r :=
    pull_congr M (inv_mul_cancel g) _ _ r
  rw [e, pull_one_center M _ hr]

/-- The field stabilizer is normal in the center stabilizer. -/
theorem fieldStab_normal (i : I) {g h : G} (hg : g ∈ ρ.stabilizer i)
    (hh : h ∈ fieldStab M i) : g⁻¹ * h * g ∈ fieldStab M i := by
  have e := fieldStab_conj M i g hh
  rwa [(ρ.mem_stabilizer i g).mp hg] at e

section Index

variable [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]

/-- The motion of the center field under the center stabilizer. -/
def centerFieldHom (i : I) :
    let K := Subalgebra.center F (C i)
    let _ : Field K := centerFieldOfSimple
    ρ.stabilizer i →* (K ≃+* K) := by
  intro K hFieldK
  let _ : Field K := hFieldK
  let equiv (h : ρ.stabilizer i) : K ≃+* K :=
    { toFun := fun r => ⟨M.pull h.property r.val, pull_center_mem M h.property r.property⟩
      invFun := fun r => ⟨(M.pull h.property).symm r.val,
        (mem_center_map_iff (M.pull h.property).symm r.val).mpr r.property⟩
      left_inv := fun r => Subtype.ext ((M.pull h.property).symm_apply_apply r.val)
      right_inv := fun r => Subtype.ext ((M.pull h.property).apply_symm_apply r.val)
      map_mul' := fun _ _ => Subtype.ext (map_mul (M.pull h.property) _ _)
      map_add' := fun _ _ => Subtype.ext (map_add (M.pull h.property) _ _) }
  exact
    { toFun := equiv
      map_one' := by
        ext r
        exact pull_one_center M i r.property
      map_mul' := fun g h => by
        ext r
        exact pull_chain_center M g.property h.property r.property }

omit [Finite F] [∀ i, Finite (C i)] in
theorem fieldStab_eq (i : I) :
    fieldStab M i = (centerFieldHom M i).ker.map (ρ.stabilizer i).subtype := by
  ext g
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨⟨g, p⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext r
    exact hp r.val r.property
  · rintro ⟨⟨g, p⟩, hk, rfl⟩
    refine ⟨p, fun r hr => ?_⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hk
    exact congrArg Subtype.val (RingEquiv.congr_fun hk ⟨r, hr⟩)

omit [Finite F] in
/-- The field stabilizer has bounded index in a faithful permutation group. -/
theorem fieldStab_index {X : Type} [Fintype X] (π : G →* Perm X)
    (hinj : Function.Injective π) (i : I) :
    (fieldStab M i).index ≤ 2 ^ (2 * Fintype.card X) * (ρ.stabilizer i).index := by
  let K := Subalgebra.center F (C i)
  let _ : Field K := centerFieldOfSimple
  let _ : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  rw [fieldStab_eq, Subgroup.index_map_subtype]
  exact Nat.mul_le_mul_right _
    (ker_ringEquiv_index_le (π.comp (ρ.stabilizer i).subtype)
      (hinj.comp (ρ.stabilizer i).subtype_injective) (centerFieldHom M i))

end Index

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
