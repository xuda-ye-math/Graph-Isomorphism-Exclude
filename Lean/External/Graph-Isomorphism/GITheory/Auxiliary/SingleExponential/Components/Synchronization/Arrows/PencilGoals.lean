module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Intertwine

@[expose] public section

/-!
# Exact source and target comparisons over the field kernel

Changing the common unit by the factor at the offset is bijective.
The factor is used only in this proof, so the operator input requires
no recovery of an inner automorphism.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

section Source

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

private def plain : Leaves M σ c := { D with V z := M.unit (c z) }

private theorem plain_iff (z : Z) (g : G) (a : (C (c z))ˣ) :
    a ∈ (plain D).T z g ↔ a ∈ D.S z g := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    change M.mul (D.step z g) (ρ.act_one _) b (M.unit _) ∈ D.S z g
    rw [M.mul_unit]
    exact hb
  · exact fun ha => ⟨a, ha, M.mul_unit _ _⟩

private theorem plain_at {i : I} {z : Z} (p : c z = i) (τ : G) :
    offset (plain D) p τ = eqUnit (F := F) p (D.U z τ) :=
  congrArg (eqUnit (F := F) p) (M.mul_unit (D.step z τ) (D.U z τ))

end Source

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

variable [IsSimpleRing (Corner i)] (fix : N ≤ fieldStab (vertex P R d).motion i)

theorem comparison_iff (V : Fin k → (Corner i)ˣ) (g : N)
    (p : (vertex P R d).labels.act i g.val = i) {u : (Corner i)ˣ}
    (hu : (vertex P R d).motion.pull p = inner F u) (a : (Corner i)ˣ) :
    (∀ t, T.evaluate B 1 t * a.val = a.val * T.evaluate B V ((T.turn B fix).act g t)) ↔
      ∀ j, eqAlg (F := F) (T.center j).symm
        (a * (T.factors g u V j)⁻¹).val ∈ B.centralizer (T.z j) := by
  simp only [T.after B fix g p hu V]
  exact (T.evaluate_iff B (T.factors g u V) a).trans
    (forall_congr' fun j => (T.block_iff B j _).symm)

omit [IsSimpleRing (Corner i)] in
theorem pencil_iff [Finite F] [∀ c : (vertex P R d).Center, IsSimpleRing (Corner c)]
    (τ : G) (g : N) :
    g ∈ T.goals (.pencil B) τ ↔ ∃ a : (Corner i)ˣ, ∀ t,
      T.evaluate B 1 t * a.val =
        a.val * T.evaluate B (T.targets τ) ((T.turn B fix).act g t) := by
  have hf := fix g.property
  have h : (vertex P R d).labels.act i g.val = i := hf.1
  obtain ⟨u, hu⟩ := IdealRows.field_inner (vertex P R d).motion hf h
  rw [T.goals_iff _ τ g h hu]
  exact exists_congr fun a => (T.comparison_iff B fix (T.targets τ) g h hu a).symm

omit [IsSimpleRing (Corner i)] in
theorem pencil_source_iff [Finite F] [∀ c : (vertex P R d).Center, IsSimpleRing (Corner c)]
    (τ : G) (g : N) :
    (∃ a, ∀ j, eqUnit (F := F) (T.center j).symm a ∈
      (Relaxation.pencil B).leaves.S (T.z j) (g.val * τ)) ↔
    ∃ a : (Corner i)ˣ, ∀ t, T.evaluate B 1 t * a.val =
      a.val * T.evaluate B (T.sources τ) ((T.turn B fix).act g t) := by
  have hf := fix g.property
  have h : (vertex P R d).labels.act i g.val = i := hf.1
  obtain ⟨u, hu⟩ := IdealRows.field_inner (vertex P R d).motion hf h
  let r := factor (vertex P R d).motion h u τ
  let D := (Relaxation.pencil B).leaves
  have e (a : (Corner i)ˣ) :
      (∀ j, eqUnit (F := F) (T.center j).symm a ∈ D.S (T.z j) (g.val * τ)) ↔
        ∀ t, T.evaluate B 1 t * (a*r).val =
          (a*r).val * T.evaluate B (T.sources τ) ((T.turn B fix).act g t) := by
    rw [T.comparison_iff B fix _ g h hu]
    refine forall_congr' fun j => ?_
    rw [← plain_iff D, offset_iff (plain D) (T.center j) (T.center (T.action.act j g))
      (T.move j g).symm h hu, plain_at]
    rfl
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_, (e a).mp ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨_, (e (a*r⁻¹)).mpr (by rw [inv_mul_cancel_right]; exact ha)⟩

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
