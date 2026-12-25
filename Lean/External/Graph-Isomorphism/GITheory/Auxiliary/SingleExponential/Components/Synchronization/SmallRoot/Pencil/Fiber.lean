module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Transport
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.FiberPass

@[expose] public section

/-!
# Extending the operator pencils from the derived subgroup
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module
open GI.Auxiliary.Residue GI.FiniteAlgebra
open Aggregate Arrows
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber


variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s k : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center}
    {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}

variable (L : Place (vertex P R d).motion i α o t)
    (T : Fiber A i ((vertex P R d).labels.stabilizer i) k) (B : Pencils A s)

/-- Use the same ordered arguments for both actions on the fiber. -/
def Place.fiber : Fiber A i (α.stabilizer o) k where
  z := T.z
  center := T.center
  action := {
    act j g := T.action.act j (L.includeLabel g)
    act_one j := by rw [map_one,T.action.act_one]
    act_mul j g h := by rw [map_mul,T.action.act_mul] }
  move j g := T.move j (L.includeLabel g)

variable [IsSimpleRing (Corner i)]

abbrev baseRule := (L.fiber T).rule B L.fixes 1
abbrev baseAnchor :=
  (baseRule L T B).anchor (T.point B) ((L.fiber T).point_fixed B L.fixes)

abbrev source (t : Fin m → G) (j : Fin m) := T.evaluate B (T.sources (t j))
abbrev target (t : Fin m → G) (j : Fin m) := T.evaluate B (T.targets (t j))

def extension : Extension L (baseRule L T B) where
  motion := T.moving B le_rfl
  restrict g v := (L.fiber T).moving_eq_turn B
    (L.fixes.trans (fieldStab_le _ _)) L.fixes g v
  center x := ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨r,rfl⟩; exact r.property⟩
  scalar a r := by
    let p : (vertex P R d).labels.stabilizer i ≤ (vertex P R d).labels.stabilizer i := le_rfl
    refine ⟨Fiber.fieldMotion p a⁻¹ r,?_,T.moving_smul B p a r⟩
    change ((Fiber.fieldMotion p a * Fiber.fieldMotion p a⁻¹) r).val = r.val
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl

private theorem rebase_offset {I : Type} {ρ : RightAction G I} {C : I → Type}
    [∀ j, Ring (C j)] [∀ j, Algebra F (C j)] (M : Motion F ρ C)
    {i j : I} (p q : Occurrence ρ i t j) (v : C i) :
    rebase M p q v = offsetMap M (Place.shift p q).property (t p.idx) v := by
  rw [rebase_shift]
  obtain ⟨r,rfl⟩ := p
  rfl

theorem source_consistent : (extension L T B).Consistent (source T B t) := by
  intro j p q
  apply LinearMap.ext
  intro v
  have h := T.source_covariant B le_rfl (Place.shift p q) (t p.idx) v
  rw [Place.shift_eq] at h
  exact (rebase_offset _ p q _).trans h.symm

theorem target_consistent : (extension L T B).Consistent (target T B t) := by
  intro j p q
  apply LinearMap.ext
  intro v
  have h := T.target_covariant B le_rfl (Place.shift p q) (t p.idx) v
  rw [Place.shift_eq] at h
  exact (rebase_offset _ p q _).trans h.symm

/-- For a question over the center, scalar multiplication on each ring
is presented by its algebra structure. -/
scoped instance anchorTower {C : Type} [Ring C] [Algebra F C] [IsSimpleRing C] :
    @IsScalarTower F (Subalgebra.center F C) C
      (@Algebra.toSMul _ _ _ _ (inferInstance : (Algebra F (Subalgebra.center F C))))
      (@Algebra.toSMul _ _ _ _ (inferInstance : (Algebra (Subalgebra.center F C) C)))
      (@Algebra.toSMul _ _ _ _ (inferInstance : (Algebra F C))) := Arrows.centerTower

omit [IsSimpleRing (Corner i)] in
theorem base_covariant [Finite F] [∀ j : (vertex P R d).Center, IsSimpleRing (Corner j)]
    {Q : Question (baseAnchor L T B)} (h : Natural Q) :
    Covariant L Q (source T B t) (target T B t) :=
  (extension L T B).covariant h (source_consistent L T B) (target_consistent L T B)

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
