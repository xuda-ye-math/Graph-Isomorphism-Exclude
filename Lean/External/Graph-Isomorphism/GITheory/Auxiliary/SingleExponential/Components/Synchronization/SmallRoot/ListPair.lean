module

public import GITheory.Auxiliary.SingleExponential.Pair
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# The two-unit test for a list of subspaces

A list of subspaces of a module is presented by one injective linear map
onto their product. The algebra acts on every coordinate, the group permutes
the coordinates and the endomorphisms of the parameter space change the
presentation. The pair has a solution at a group element exactly when one
unit of the algebra carries every subspace of the permuted source list onto
the corresponding subspace of the target list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Position.Batches GI.FiniteAlgebra Module MulOpposite

/-- Presentations of a list of subspaces of `P` indexed by `Z`. -/
def Rows (F R P Z : Type) [Field F] [AddCommGroup R] [Module F R] [AddCommGroup P]
    [Module F P] := R →ₗ[F] (Z → P)

namespace Rows

variable {F R P Z J A : Type} [Field F] [AddCommGroup R] [Module F R] [AddCommGroup P]
    [Module F P] [Group J] [Ring A] [Algebra F A] [Module Aᵐᵒᵖ P] [IsScalarTower F Aᵐᵒᵖ P]
    [SMulCommClass Aᵐᵒᵖ F P]

instance : AddCommGroup (Rows F R P Z) := inferInstanceAs (AddCommGroup (R →ₗ[F] (Z → P)))

instance : Module F (Rows F R P Z) := inferInstanceAs (Module F (R →ₗ[F] (Z → P)))

/-- A presentation as a linear map. -/
def map (v : Rows F R P Z) : R →ₗ[F] (Z → P) := v

theorem ext {v u : Rows F R P Z} (h : ∀ x z, v.map x z = u.map x z) : v = u :=
  LinearMap.ext fun x => funext fun z => h x z

/-- The action of the algebra on every coordinate. -/
def scale (a : Aᵐᵒᵖ) : (Z → P) →ₗ[F] (Z → P) where
  toFun w z := a • w z
  map_add' w u := funext fun z => smul_add a (w z) (u z)
  map_smul' f w := funext fun z => smul_comm a f (w z)

instance : Module Aᵐᵒᵖ (Rows F R P Z) where
  smul a v := (scale a).comp v
  one_smul _ := LinearMap.ext fun _ => funext fun _ => one_smul _ _
  mul_smul _ _ _ := LinearMap.ext fun _ => funext fun _ => mul_smul _ _ _
  smul_zero _ := LinearMap.comp_zero _
  smul_add _ _ _ := LinearMap.comp_add _ _ _
  add_smul _ _ _ := LinearMap.ext fun _ => funext fun _ => add_smul _ _ _
  zero_smul _ := LinearMap.ext fun _ => funext fun _ => zero_smul _ _

omit [Algebra F A] [IsScalarTower F Aᵐᵒᵖ P] in
theorem smul_map (a : Aᵐᵒᵖ) (v : Rows F R P Z) (x : R) (z : Z) :
    (a • v).map x z = a • v.map x z := rfl

instance : IsScalarTower F Aᵐᵒᵖ (Rows F R P Z) :=
  ⟨fun f a v => LinearMap.ext fun x => funext fun z => smul_assoc f a (v.map x z)⟩

instance : Module (Module.End F R)ᵐᵒᵖ (Rows F R P Z) where
  smul b v := LinearMap.comp v.map b.unop
  one_smul v := LinearMap.comp_id v.map
  mul_smul _ _ _ := rfl
  smul_zero _ := LinearMap.zero_comp _
  smul_add _ _ _ := LinearMap.add_comp _ _ _
  add_smul _ _ v := LinearMap.comp_add _ _ v.map
  zero_smul v := LinearMap.comp_zero v.map

theorem end_smul_map (b : (Module.End F R)ᵐᵒᵖ) (v : Rows F R P Z) (x : R) :
    (b • v).map x = v.map (b.unop x) := rfl

instance : IsScalarTower F (Module.End F R)ᵐᵒᵖ (Rows F R P Z) :=
  ⟨fun f b v => LinearMap.ext fun x => (map_smul v.map f (b.unop x))⟩

variable (σ : RightAction J Z)

/-- Permutation of the coordinates. -/
def shift (g : J) : (Z → P) ≃ₗ[F] (Z → P) where
  toFun w z := w (σ.act z g⁻¹)
  invFun w z := w (σ.act z g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := funext fun z => by
    change w (σ.act (σ.act z g) g⁻¹) = w z
    rw [← σ.act_mul, mul_inv_cancel, σ.act_one]
  right_inv w := funext fun z => by
    change w (σ.act (σ.act z g⁻¹) g) = w z
    rw [← σ.act_mul, inv_mul_cancel, σ.act_one]

/-- The action of the group on presentations. -/
def turn (g : J) : Rows F R P Z ≃ₗ[F] Rows F R P Z where
  toFun v := (shift (F := F) (P := P) σ g).toLinearMap.comp v.map
  invFun v := (shift (F := F) (P := P) σ g).symm.toLinearMap.comp v.map
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl
  left_inv v := LinearMap.ext fun x => (shift (F := F) σ g).symm_apply_apply (v.map x)
  right_inv v := LinearMap.ext fun x => (shift (F := F) σ g).apply_symm_apply (v.map x)

theorem turn_map (g : J) (v : Rows F R P Z) (x : R) (z : Z) :
    (turn σ g v).map x z = v.map x (σ.act z g⁻¹) := rfl

/-- The genuine action by permutation of the coordinates. -/
def action : ProjectiveRight F J (Rows F R P Z) where
  act := turn σ
  act_mul g h := ⟨1, fun v => by
    rw [Units.val_one, one_smul]
    refine ext fun x z => ?_
    rw [turn_map, turn_map, turn_map, mul_inv_rev, σ.act_mul]⟩

/-- The two-unit test for lists of subspaces. The block permutation commutes with both
algebras. -/
def pair : Pair F J (Rows F R P Z) A (Module.End F R) where
  D :=
    { action := action σ
      one := fun v => ext fun x z => by
        change v.map x (σ.act z 1⁻¹) = v.map x z
        rw [inv_one, σ.act_one]
      commutes := fun _ _ _ => rfl }
  commutes _ _ _ := rfl
  cross _ _ _ := rfl

theorem move_map (g : J) (a : Aˣ) (b : (Module.End F R)ˣ) (v : Rows F R P Z) (x : R)
    (z : Z) :
    ((pair σ).move g a b v).map x z = op a.val • v.map (b.val x) (σ.act z g⁻¹) := by
  rw [Pair.move_apply, Context.move_apply]
  rfl

/-- The unit `a` carries the source list permuted by `g` onto the target list. -/
def Matches (L L' : Z → Submodule F P) (g : J) (a : Aˣ) : Prop :=
  ∀ z w, w ∈ L (σ.act z g⁻¹) ↔ op a.val • w ∈ L' z

/-- A presentation of the product of a list. -/
structure Presents (v : Rows F R P Z) (L : Z → Submodule F P) : Prop where
  injective : Function.Injective v.map
  range : LinearMap.range v.map = Submodule.pi Set.univ L

omit [IsScalarTower F Aᵐᵒᵖ P] [SMulCommClass Aᵐᵒᵖ F P] in
theorem unit_cancel (a : Aˣ) (w : P) : op (a⁻¹).val • op a.val • w = w := by
  rw [← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]

omit [IsScalarTower F Aᵐᵒᵖ P] [SMulCommClass Aᵐᵒᵖ F P] in
theorem cancel_unit (a : Aˣ) (w : P) : op a.val • op (a⁻¹).val • w = w := by
  rw [← mul_smul, ← op_mul, Units.inv_mul, op_one, one_smul]

/-- The combined motion of all coordinates. -/
def carry (g : J) (a : Aˣ) : (Z → P) ≃ₗ[F] (Z → P) where
  toFun w z := op a.val • w (σ.act z g⁻¹)
  invFun w z := op (a⁻¹).val • w (σ.act z g)
  map_add' w u := funext fun z => smul_add (op a.val) (w (σ.act z g⁻¹)) (u (σ.act z g⁻¹))
  map_smul' f w := funext fun z => smul_comm (op a.val) f (w (σ.act z g⁻¹))
  left_inv w := funext fun z => by
    change op (a⁻¹).val • op a.val • w (σ.act (σ.act z g) g⁻¹) = w z
    rw [unit_cancel, ← σ.act_mul, mul_inv_cancel, σ.act_one]
  right_inv w := funext fun z => by
    change op a.val • op (a⁻¹).val • w (σ.act (σ.act z g⁻¹) g) = w z
    rw [cancel_unit, ← σ.act_mul, inv_mul_cancel, σ.act_one]

variable {σ}

omit [Algebra F A] [IsScalarTower F Aᵐᵒᵖ P] in
theorem carry_mem {L L' : Z → Submodule F P} {g : J} {a : Aˣ} (h : Matches σ L L' g a)
    (w : Z → P) :
    w ∈ Submodule.pi Set.univ L ↔ carry (F := F) σ g a w ∈ Submodule.pi Set.univ L' := by
  rw [Submodule.mem_pi, Submodule.mem_pi]
  constructor
  · intro hw z _
    exact (h z _).mp (hw _ (Set.mem_univ _))
  · intro hw z _
    have m := (h (σ.act z g) (w (σ.act (σ.act z g) g⁻¹))).mpr (hw _ (Set.mem_univ _))
    rwa [← σ.act_mul, mul_inv_cancel, σ.act_one] at m

/-- Solutions of the pair are exactly the simultaneous matches of all members. -/
theorem solutions_iff {L L' : Z → Submodule F P} {v y : Rows F R P Z}
    (hv : Presents v L) (hy : Presents y L') (g : J) :
    g ∈ (pair (A := A) σ).solutions v y ↔ ∃ a : Aˣ, Matches σ L L' g a := by
  classical
  constructor
  · rintro ⟨a, b, e⟩
    have eq (x : R) (z : Z) : op a.val • v.map (b.val x) (σ.act z g⁻¹) = y.map x z := by
      rw [← move_map, e]
    refine ⟨a, fun z w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · have mem : Function.update (0 : Z → P) (σ.act z g⁻¹) w ∈ Submodule.pi Set.univ L := by
        rw [Submodule.mem_pi]
        intro t _
        by_cases ht : t = σ.act z g⁻¹
        · subst ht
          rwa [Function.update_self]
        · rw [Function.update_of_ne ht]
          exact (L t).zero_mem
      rw [← hv.range] at mem
      obtain ⟨x, hx⟩ := mem
      have hin : y.map ((b⁻¹).val x) ∈ Submodule.pi Set.univ L' :=
        hy.range ▸ LinearMap.mem_range_self _ _
      have at_z := (Submodule.mem_pi.mp hin) z (Set.mem_univ z)
      rw [← eq] at at_z
      have bb : b.val ((b⁻¹).val x) = x := by
        exact congrArg (fun e : Module.End F R => e x) b.mul_inv
      rw [bb, hx, Function.update_self] at at_z
      exact at_z
    · have mem : Function.update (0 : Z → P) z (op a.val • w) ∈ Submodule.pi Set.univ L' := by
        rw [Submodule.mem_pi]
        intro t _
        by_cases ht : t = z
        · subst ht
          rwa [Function.update_self]
        · rw [Function.update_of_ne ht]
          exact (L' t).zero_mem
      rw [← hy.range] at mem
      obtain ⟨x, hx⟩ := mem
      have at_z := congrFun hx z
      rw [← eq, Function.update_self] at at_z
      have same := congrArg (fun u => op (a⁻¹).val • u) at_z
      change op (a⁻¹).val • op a.val • _ = op (a⁻¹).val • op a.val • w at same
      rw [unit_cancel, unit_cancel] at same
      rw [← same]
      have hin : v.map (b.val x) ∈ Submodule.pi Set.univ L :=
        hv.range ▸ LinearMap.mem_range_self _ _
      exact (Submodule.mem_pi.mp hin) _ (Set.mem_univ _)
  · rintro ⟨a, h⟩
    have fwd (x : R) : ∃ t : R, carry (F := F) σ g a (v.map t) = y.map x := by
      have m : (carry (F := F) σ g a).symm (y.map x) ∈ Submodule.pi Set.univ L := by
        rw [carry_mem h, LinearEquiv.apply_symm_apply, ← hy.range]
        exact LinearMap.mem_range_self _ _
      rw [← hv.range] at m
      obtain ⟨t, ht⟩ := m
      exact ⟨t, by rw [ht, LinearEquiv.apply_symm_apply]⟩
    have bwd (t : R) : ∃ x : R, carry (F := F) σ g a (v.map t) = y.map x := by
      have m : carry (F := F) σ g a (v.map t) ∈ Submodule.pi Set.univ L' :=
        (carry_mem h _).mp (hv.range ▸ LinearMap.mem_range_self _ _)
      rw [← hy.range] at m
      obtain ⟨x, hx⟩ := m
      exact ⟨x, hx.symm⟩
    choose f hf using fwd
    choose k hk using bwd
    have inj : Function.Injective fun t => carry (F := F) σ g a (v.map t) :=
      (carry (F := F) σ g a).injective.comp hv.injective
    have kf (x : R) : k (f x) = x := hy.injective (by rw [← hk, hf])
    have fk (t : R) : f (k t) = t := inj (by
      change carry (F := F) σ g a (v.map (f (k t))) = carry (F := F) σ g a (v.map t)
      rw [hf, ← hk])
    let b : R →ₗ[F] R :=
      { toFun := f
        map_add' := fun x x' => inj (by
          change carry (F := F) σ g a (v.map (f (x + x'))) = carry (F := F) σ g a (v.map (f x + f x'))
          rw [hf, map_add, map_add, map_add, hf, hf])
        map_smul' := fun c x => inj (by
          change carry (F := F) σ g a (v.map (f (c • x))) = carry (F := F) σ g a (v.map (c • f x))
          rw [hf, map_smul, map_smul, map_smul, hf]) }
    let b' : R →ₗ[F] R :=
      { toFun := k
        map_add' := fun t t' => hy.injective (by
          rw [← hk, map_add, map_add, map_add, hk, hk])
        map_smul' := fun c t => hy.injective (by
          rw [← hk, map_smul, map_smul, map_smul, hk]
          rfl) }
    let u : (Module.End F R)ˣ :=
      ⟨b, b', LinearMap.ext fk, LinearMap.ext kf⟩
    refine ⟨a, u, ext fun x z => ?_⟩
    rw [move_map]
    exact congrFun (hf x) z

end Rows

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
