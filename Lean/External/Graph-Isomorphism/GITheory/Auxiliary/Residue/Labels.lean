module

public import GITheory.Auxiliary.Residue.Ranks

@[expose] public section

/-!
# Enumerating central labels through the center

The center of a semisimple ring is reduced. Its primitive idempotents
are precisely the primitive central idempotents of the ambient ring.
Both statements follow directly from inner inverses and centrality.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Center

open Module GI.FiniteAlgebra

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

theorem reduced [IsSemisimpleRing A] : IsReduced (Subalgebra.center F A) := by
  constructor
  intro z hz
  obtain ⟨n,hn⟩ := hz.map (Subalgebra.center F A).val
  change z.val ^ n = 0 at hn
  obtain ⟨y,hy⟩ := inner_inverse z.val
  rw [← Subalgebra.mem_center_iff.mp z.property y,mul_assoc] at hy
  have step (k : ℕ) : y * z.val ^ (k+2) = z.val ^ (k+1) := by
    rw [show k+2 = 2+k by omega,pow_add,pow_two,← mul_assoc,hy,pow_succ']
  have h : ∀ m : ℕ, z.val ^ (m+1) = 0 → z.val = 0 := by
    intro m
    induction m with
    | zero => rw [Nat.zero_add,pow_one]; exact id
    | succ k ih =>
      intro e
      apply ih
      rw [← step k,e,mul_zero]
  exact Subtype.ext (h n (by rw [pow_succ,hn,zero_mul]))

def down (x : Label (Subalgebra.center F A)) : Label A := by
  refine ⟨x.val.val,x.property.1.map (Subalgebra.center F A).val,
    fun y => (Subalgebra.mem_center_iff.mp x.val.property y).symm,
    fun he => x.property.2.2.1 (Subtype.ext he),?_⟩
  intro a ha hc h
  let z : Subalgebra.center F A := ⟨a,Subalgebra.mem_center_iff.mpr fun x => (hc x).symm⟩
  have hi : IsIdempotentElem z := Subtype.ext ha.eq
  exact (x.property.2.2.2 z hi (mul_comm z) (Subtype.ext h)).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

def up (e : Label A) : Label (Subalgebra.center F A) := by
  let z : Subalgebra.center F A :=
    ⟨e.val,Subalgebra.mem_center_iff.mpr fun y => (e.property.2.1 y).symm⟩
  refine ⟨z,Subtype.ext e.property.1.eq,mul_comm z,
    fun h => e.property.2.2.1 (congrArg Subtype.val h),?_⟩
  intro a ha _ h
  have hc (x : A) := (Subalgebra.mem_center_iff.mp a.property x).symm
  exact (e.property.2.2.2 _ (ha.map (Subalgebra.center F A).val) hc
    (congrArg Subtype.val h)).imp Subtype.ext Subtype.ext

theorem down_up (e : Label A) : down (up (F := F) e) = e := rfl

end GI.Auxiliary.Residue.Center
