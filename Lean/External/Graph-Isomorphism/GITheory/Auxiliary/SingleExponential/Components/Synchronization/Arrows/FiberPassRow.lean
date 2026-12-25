module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.FiberShift
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Aligned

@[expose] public section

/-!
# Passing a leaf test after an arbitrary initial transport
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot GI.FiniteAlgebra

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {i j l : I} {r g n t : G}

theorem aligned_offset (p : ρ.act i r = j) (e : ρ.act j g = l)
    (h : ρ.act i n = i) (q : ρ.act i t = l) (eq : r*g = n*t)
    (u : (C j)ˣ) (a : (C i)ˣ) (ha : SmallRoot.Pencil.Aligned M p e q u a) (x : C i) :
    inner F (M.mul p e 1 u) (offsetMap M h t x) = inner F a x := by
  obtain ⟨y,rfl⟩ := (M.pull q).surjective x
  have d : offsetMap M h t (M.pull q y) = M.pull (chain h q) y := by
    cases q
    rw [offsetMap,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
  rw [d,← SmallRoot.pull_congr M eq (chain p e) (chain h q),← ha y]
  have c := carry_product M p e 1 u y
  rw [Ideals.carry_apply (M.pull p) 1,Units.val_one,inv_one,Units.val_one,one_mul,mul_one] at c
  exact c

section Leaf

variable {σ : RightAction G Z} {c : Z → I} (D : Leaves M σ c) {z : Z}

theorem initialPath (D : Leaves M σ c) (p : c z = i) (r : G) :
    ρ.act i r = c (σ.act z r) :=
  (congrArg (fun w => ρ.act w r) p.symm).trans (D.step _ _)

/-- A passing correction can replace the chosen witness after the first step. -/
theorem pass_at (p : c z = i) (r g : G) (u : (C (ρ.act i r))ˣ) (v : (C (c z))ˣ) (x : C i)
    (h :
      let b := M.mul (D.step z r) (D.step (σ.act z r) g) (D.U z r)
        (eqUnit (F := F) (initialPath D p r) u)
      (b⁻¹).val * eqAlg (F := F) p.symm x * b.val =
        (v⁻¹).val * eqAlg (F := F) p.symm x * v.val) :
    ((eqUnit (F := F) p (D.U z r))⁻¹).val * x * (eqUnit (F := F) p (D.U z r)).val =
      inner F (M.mul (rfl : ρ.act i r = _) (rfl : ρ.act (ρ.act i r) g = _) 1 u)
        (((eqUnit (F := F) p v)⁻¹).val * x * (eqUnit (F := F) p v).val) := by
  have e := congrArg (eqAlg (F := F) p) h
  simp only [map_mul,eqAlg_apply_symm,← eqUnit_val,map_inv] at e
  let q := (initialPath D p r).symm
  have ek := (D.step (σ.act z r) g).symm.trans (congrArg (fun j => ρ.act j g) q)
  rw [eqUnit_mul M p q ek (D.step z r) (D.step _ g)] at e
  have eu : eqUnit (F := F) q (eqUnit (F := F) (initialPath D p r) u) = u :=
    eqUnit_symm_apply _ _
  rw [eu] at e
  rw [← e]
  let b := M.mul (rfl : ρ.act i r = _) (rfl : ρ.act (ρ.act i r) g = _) 1 u
  let a := eqUnit (F := F) p (D.U z r)
  have rel : M.mul (rfl : ρ.act i r = _) (rfl : ρ.act (ρ.act i r) g = _) a u = a*b := by
    simp only [b,Motion.mul,one_mul,mul_assoc]
  rw [rel]
  change (a⁻¹).val * x * a.val = b.val * (((a*b)⁻¹).val * x * (a*b).val) * (b⁻¹).val
  simp only [mul_inv_rev,Units.val_mul,mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv,mul_one]

end Leaf

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
