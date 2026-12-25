module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Aligned

@[expose] public section

/-!
# Changing a correction to base coordinates

The defining square is an equality of conjugation actions. The scalar
ambiguity in solving it disappears when testing a coset of an algebra
which contains the center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module


section Ring

variable {A : Type} [Ring A] (F : Type) [Field F] [Algebra F A]

theorem inner_mul (u v : Aˣ) (x : A) :
    inner F (u*v) x = inner F u (inner F v x) := by
  change (u*v).val*x*((u*v)⁻¹).val = u.val*(v.val*x*(v⁻¹).val)*(u⁻¹).val
  simp only [Units.val_mul,mul_inv_rev,mul_assoc]

theorem inner_cancel (u v : Aˣ) (x : A) :
    inner F (u * v⁻¹) (inner F v x) = inner F u x := by
  rw [← inner_mul,inv_mul_cancel_right]

theorem same_inner {u v : Aˣ} (e : ∀ x, inner F u x = inner F v x)
    (D : Subalgebra F A) (center : Subalgebra.center F A ≤ D)
    (hv : v.val ∈ D) : u.val ∈ D := by
  have c : (v⁻¹ * u).val ∈ Subalgebra.center F A := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    apply Bridge.central_of_conj u v (Y := inner F u x)
    · change u.val * x * (u⁻¹).val * u.val = _
      rw [Units.inv_mul_cancel_right]
    rw [e]
    change v.val * x * (v⁻¹).val * v.val = _
    rw [Units.inv_mul_cancel_right]
  have t := D.mul_mem hv (center c)
  rwa [← Units.val_mul,mul_inv_cancel_left] at t

end Ring

variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {r t z g h : G}

def Aligned (M : Motion F ρ C) (p : ρ.act b r = i) (e : ρ.act i g = j)
    (q : ρ.act b t = j) (u : (C i)ˣ) (s : (C b)ˣ) : Prop :=
  ∀ x, M.pull p (carry (M.pull e) u x) = inner F s (M.pull q x)

namespace Aligned

variable {p : ρ.act b r = i} {e : ρ.act i g = j} {q : ρ.act b t = j}
    {u v : (C i)ˣ} {s w : (C b)ˣ}

theorem identity (M : Motion F ρ C) (p : ρ.act b r = i) :
    Aligned M p (ρ.act_one i) p (M.unit i) 1 := by
  intro x
  rw [carry_identity]
  change _ = (1 : (C b)ˣ).val * _ * _
  simp only [inv_one,Units.val_one,one_mul,mul_one]

theorem product {a : ρ.act j h = k} {c : ρ.act b z = k} {v : (C j)ˣ}
    (hu : Aligned M p e q u s) (hv : Aligned M q a c v w) :
    Aligned M p (chain e a) c (M.mul e a u v) (s*w) := by
  intro x
  rw [carry_product,hu _,hv _,inner_mul]

theorem ratio (hu : Aligned M p e q u s) (hv : Aligned M p e q v w)
    (D : Subalgebra F (C b)) (center : Subalgebra.center F (C b) ≤ D)
    (hs : (s * w⁻¹).val ∈ D) :
    M.pull p (u * v⁻¹).val ∈ D := by
  refine same_inner F (u := M.send p (u * v⁻¹)) ?_ D center hs
  intro x
  obtain ⟨y,rfl⟩ := (M.pull p).surjective x
  obtain ⟨a,rfl⟩ := (carry (M.pull e) v).surjective y
  calc
    _ = M.pull p (inner F (u*v⁻¹) (carry (M.pull e) v a)) := by
      change (M.send p _).val * _ * _ = M.pull p ((u * v⁻¹).val * _ * _)
      rw [← map_inv,M.send_val,M.send_val,map_mul (M.pull p),map_mul (M.pull p)]
    _ = _ := by
      rw [hv a,inner_cancel,← hu a]
      exact congrArg (M.pull p) (inner_cancel F u v _)

variable [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]
    (p : ρ.act b r = i) (e : ρ.act i g = j) (q : ρ.act b t = j)
    (eq : r*g = h*t) (fix : h ∈ fieldStab M b)

include eq fix

theorem fromSource (u : (C i)ˣ) : ∃ s, Aligned M p e q u s := by
  have a : ρ.act b h = b := fix.1
  obtain ⟨d,hd⟩ := IdealRows.field_inner M fix a
  exact ⟨_,IdealRows.align M p e a q d eq hd u⟩

theorem fromBase (s : (C b)ˣ) : ∃ u, Aligned M p e q u s := by
  have a : ρ.act b h = b := fix.1
  obtain ⟨d,hd⟩ := IdealRows.field_inner M fix a
  obtain ⟨u,rfl⟩ := IdealRows.onto M p e a q d s
  exact ⟨_,IdealRows.align M p e a q d eq hd u⟩

end Aligned

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
