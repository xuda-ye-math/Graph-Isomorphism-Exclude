module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Space

@[expose] public section

/-!
# Recovering group representatives of section vectors

Suffix pivots express a vector in the supplied generators. Multiplying
their powers in the original cover gives a lift with no quotient choice.
-/

namespace GI.Vector.Affine.Frame.Chief.Elementary

open GI.FiniteAlgebra GI.Faithful.Layer
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {B : N.NormalNode} (e : Elementary N B)

def liftAux : List e.upper.group → e.V → e.upper.group
  | [], _ => 1
  | x::xs, z =>
    let c := e.suffix.pivot x xs z
    x ^ c.val * liftAux xs (z - c • e.suffix.row x)

theorem liftAux_spec (l : List e.upper.group) (z : e.V) (hz : z ∈ e.suffix.space l) :
    Additive.ofMul (e.image (e.liftAux l z)) = z := by
  induction l generalizing z with
  | nil =>
    have he : z = 0 := by simpa [Suffix.space,rowSpan] using hz
    rw [liftAux,map_one,he]
    rfl
  | cons x xs ih =>
    let c := e.suffix.pivot x xs z
    change Additive.ofMul (e.image (x ^ c.val * e.liftAux xs (z - c • e.suffix.row x))) = _
    rw [map_mul,map_pow,ofMul_mul,ofMul_pow,ih _ (e.suffix.tail x xs hz)]
    change c.val • e.suffix.row x + (z - c • e.suffix.row x) = z
    rw [← Nat.cast_smul_eq_nsmul (ZMod e.q), ZMod.natCast_zmod_val,add_comm,sub_add_cancel]

def lift (z : e.V) : e.upper.group := e.liftAux e.handles z

theorem lift_spec (z : e.V) : e.image (e.lift z) = z.toMul :=
  Additive.ofMul.injective (e.liftAux_spec _ z (e.spans.ge Submodule.mem_top))

end GI.Vector.Affine.Frame.Chief.Elementary
