module

public import GIMachine.WindowInput.Pair.Build
public import GIReduce.Bound.Window.Packet

@[expose] public section

/-!
# The square packet depends only on the visible coset data

The source generators appear in left-then-right order. Inverting the
product representative in the action inverts its two coordinates.
All occurrences of the cover subgroup vanish from the serialized fields.
-/

namespace GI.RAM.WindowInput.Pair

open Window GI.Faithful GI.Faithful.Window

variable {d : ℕ} (x : Input d)

abbrev visible (xs : List x.cover.group) := xs.map x.cover.group.subtype

theorem original :
    x.payload.encode = packet (visible x x.cover.generators) (visible x x.cover.relations)
      (visible x x.left.generators) x.left.rep.val
      (visible x x.right.generators) x.right.rep.val := rfl

theorem visible_generators :
    (task x).gens = generators (visible x x.left.generators) (visible x x.right.generators) := by
  change (productGenerators x.left.generators x.right.generators).map (action x) = _
  rw [productGenerators,List.map_append,generators,visible,visible,
    List.map_map,List.map_map,List.map_map,List.map_map]
  rfl

theorem visible_shift :
    (task x).shift = pairedTable (x.left.rep.val)⁻¹ (x.right.rep.val)⁻¹ := by
  change (action x (source x).rep)⁻¹ = _
  rw [← map_inv]
  rfl

theorem projected :
    (task x).encode = pairedBits (visible x x.left.generators) x.left.rep.val
      (visible x x.right.generators) x.right.rep.val := by
  change Codec.nat.put (x.degree*x.degree) ++
    ((Codec.permutation (x.degree*x.degree)).list.put (task x).gens ++
      (Codec.permutation (x.degree*x.degree)).put (task x).shift) ++
        List.ofFn (@GI.Faithful.Window.diagonal x.degree) = _
  rw [visible_generators,visible_shift,pairedBits,suffixBits,
    marked_grid (@GI.Faithful.Window.diagonal x.degree) diagonal_pair,List.append_assoc,List.append_assoc]

theorem size_cost :
    1600*(x.degree+1)^6 ≤ (task x).size^10 := by
  have hd : x.degree+1 ≤ (task x).size := by
    change x.degree+1 ≤ 16 + x.degree*x.degree
    nlinarith [Nat.le_mul_self x.degree]
  have hc : 1600 ≤ (task x).size^4 :=
    (by decide : 1600 ≤ 16^4).trans (Nat.pow_le_pow_left (task x).small _)
  rw [show 10 = 4+6 from rfl,pow_add]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hd _)

end GI.RAM.WindowInput.Pair
