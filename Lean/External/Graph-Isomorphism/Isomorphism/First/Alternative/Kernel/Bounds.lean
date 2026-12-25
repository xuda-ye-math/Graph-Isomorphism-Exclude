module

public import Isomorphism.First.Alternative.Kernel.Expressions
public import Isomorphism.First.Alternative.Promotion.Word

@[expose] public section

/-!
# Size and work bounds for the generator procedure

The enlarged degree is at most twice the original degree. The prefix
solver can return a quadratic list at this enlarged degree, so the
intermediate list is charged before recompression.
-/

namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula

def volume (n : ℕ) := (2*n+2)^5

theorem volume_poly : Poly volume := by
  refine ⟨2^5,5,fun n => ?_⟩
  rw [volume,← Nat.mul_pow,Nat.mul_add,Nat.mul_one]

theorem fixed_poly (A b : ℕ) : Poly (fun n => A*(volume n)^b) := by
  refine ⟨A*(2^5)^b,5*b,fun n => ?_⟩
  change A*(volume n)^b ≤ _
  rw [volume,show 2*n+2 = 2*(n+1) by omega,Nat.mul_pow,Nat.mul_pow,
    Nat.mul_assoc A,← Nat.pow_mul,← Nat.pow_mul]

theorem width_volume {m n : ℕ} (h : m ≤ 2*n) : Promotion.width m ≤ volume n :=
  Nat.pow_le_pow_left (Nat.add_le_add_right h _) _

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

theorem key_size : (Promotion.key t.cell).length ≤ volume x.degree :=
  (Promotion.key_length t).trans (width_volume (by omega))

theorem payload_size (x : Faithful.Input d) : x.payload.encode.length ≤ volume x.degree :=
  ((Nat.le_add_left _ 16).trans (x.compressed_size x.compact)).trans
    (width_volume (by omega))

theorem fixed_count : (fixed t).length ≤ (t.m+x.degree)^2 := by
  rw [pow_two]
  exact prefix_length _ _

theorem fixed_size : (Promotion.list (fixed t)).length ≤ volume x.degree :=
  (Promotion.short_size _ (fixed_count t)).trans (width_volume (by have := t.length; omega))

theorem units {n l m : ℕ} (hm : m ≤ 2*n) (hl : l ≤ (2*n)^2) :
    16+m+l ≤ volume n := by
  unfold volume
  ring_nf at hl ⊢
  omega

theorem prefix_units : 16+(t.m+x.degree)+(extended t).length ≤ volume x.degree := by
  apply units (by have := t.length; omega)
  rw [extended,List.length_map]
  exact x.compact.1.trans (Nat.pow_le_pow_left (by omega) _)

theorem compact_units : 16+x.degree+(stripped t).length ≤ volume x.degree := by
  apply units (by omega)
  rw [stripped,List.length_map]
  exact (fixed_count t).trans (Nat.pow_le_pow_left (by have := t.length; omega) _)

end GI.RAM.FrameTable.Kernel
