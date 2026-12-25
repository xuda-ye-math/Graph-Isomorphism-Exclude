module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Blocks

@[expose] public section

/-!
# Corrected pullbacks between the child blocks

These pullbacks need no matrix splitting. On the operator blocks
they are genuinely composable and on a field-fixing subgroup they
are linear over the whole center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

variable {j l m : Fin k} {g h : N}

def link (e : T.action.act j g = l) : Corner i ≃ₐ[F] Corner i :=
  along A.rules (T.center j) (T.center l) ((T.move j g).symm.trans (congrArg T.z e))

theorem link_eq (e : T.action.act j g = l)
    (p : (vertex P R d).labels.act i g.val = i) {u : (Corner i)ˣ}
    (hu : (vertex P R d).motion.pull p = inner F u) (t : Corner i) :
    T.link e t = inner F (conjugator A.rules (T.center j) g.val u) t :=
  along_apply A.rules _ _ _ p hu t

theorem link_one (j : Fin k) (t : T.block B j) :
    T.link (T.action.act_one j) t.val = t.val := by
  change eqAlg (F := F) (T.center j)
    (carry A.rules (A.action.act_one (T.z j)) (eqAlg (F := F) (T.center j).symm t.val)) = _
  rw [carry_one A.rules (T.of_block B j t), eqAlg_apply_symm]

theorem link_mul (e : T.action.act j g = l) (a : T.action.act l h = m)
    (t : T.block B m) :
    T.link (chain e a) t.val = T.link e (T.link a t.val) := by
  have b := carry_chain A.rules ((T.move j g).symm.trans (congrArg T.z e))
    ((T.move l h).symm.trans (congrArg T.z a)) (T.of_block B m t)
  simp only [link, along, AlgEquiv.trans_apply, eqAlg_symm_apply]
  exact congrArg (eqAlg (F := F) (T.center j)) b

omit T in
private theorem mem_carry {z w : A.Index} {r : G}
    (e : A.action.act z r = w) (t : Corner (A.c w)) :
    t ∈ B.T w ↔ carry A.rules e t ∈ B.T z := by
  subst w
  exact B.stable _ _ _

theorem link_mem (e : T.action.act j g = l) (t : Corner i) :
    t ∈ T.block B l ↔ T.link e t ∈ T.block B j := by
  simp only [block_mem, link, along, AlgEquiv.trans_apply, eqAlg_symm_apply]
  exact mem_carry B _ _

theorem link_scalar (fix : N ≤ fieldStab (vertex P R d).motion i)
    (e : T.action.act j g = l) (r : K) : T.link e r.val = r.val := by
  obtain ⟨p,hp⟩ := fix g.property
  let v := eqUnit (F := F) (T.center j) (A.rules.U (T.z j) g.val)
  change eqAlg (F := F) (T.center j)
    (carry A.rules ((T.move j g).symm.trans (congrArg T.z e))
      (eqAlg (F := F) (T.center l).symm r.val)) = _
  rw [carry_apply, map_mul, map_mul, eqAlg_pull _ (T.center j) (T.center l),
    eqAlg_apply_symm, hp _ r.property, ← eqUnit_val, ← eqUnit_val, map_inv]
  change v.val * r.val * (v⁻¹).val = _
  rw [← r.property.comm, mul_assoc, Units.mul_inv, mul_one]

theorem link_smul (fix : N ≤ fieldStab (vertex P R d).motion i)
    (e : T.action.act j g = l) (r : K) (t : Corner i) :
    T.link e (r • t) = r • T.link e t := by
  change T.link e (r.val * t) = r.val * T.link e t
  rw [map_mul, T.link_scalar fix e r]

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
