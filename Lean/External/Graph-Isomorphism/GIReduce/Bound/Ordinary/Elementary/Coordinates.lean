module

public import GIReduce.Bound.Ordinary.Elementary.Slots

@[expose] public section

/-!
# The precise action on a supporting piece

On a single piece, a kernel element acts by conjugation by its own
coordinate. That coordinate acts trivially as soon as it vanishes
modulo the upper denominator, because the elementary section is
abelian. This applies to every supporting piece independently.
-/

namespace GI.Faithful.Ordinary.Elementary.Slots

open GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Frame j) (B U : Slice j.base)
    [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group)

abbrev projected (i : Fin F.m) := F.imagePart (Frame.lower B hb) i

def coordinate (i : Fin F.m) : F.kernel →* projected F B hb i :=
  ((Frame.lower B hb).comp (F.factor i)).codRestrict _
    fun g => ⟨_,⟨g,rfl⟩,rfl⟩

theorem coordinate_onto (i : Fin F.m) : Function.Surjective (coordinate F B hb i) := by
  rintro ⟨_,_,⟨g,rfl⟩,rfl⟩
  exact ⟨g,rfl⟩

theorem coordinate_act (i : Fin F.m) (g : F.kernel) (x : Space B U)
    (hx : x ∈ piece F B U hb i) :
    ((action B U).act g.val x).toMul.val =
      (coordinate F B hb i g).val⁻¹ * x.toMul.val * (coordinate F B hb i g).val := by
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := (mem_piece F B U hb i x).mp hx
  have he := F.conjugate g.val⁻¹ u (g⁻¹ * u * g)
    (by rw [inv_inv]; rfl) i
  have ht : F.slots g.val⁻¹ = 1 := F.trivial (F.kernel.inv_mem g.property)
  rw [ht,Equiv.Perm.one_apply,map_mul,map_mul,map_inv] at he
  have hc := congrArg (Frame.lower B hb) he
  simp only [map_mul,map_inv] at hc
  rw [act,← hu]
  exact hc.symm

theorem passage (y : j.cover.denote) :
    B.passage U v.strict.le (Frame.lower B hb y) =
      Frame.lower U (hb.trans v.strict.le) y := by
  obtain ⟨g,rfl⟩ := j.cover.project_surjective y
  rfl

theorem coordinate_kills (i : Fin F.m) (g : F.kernel)
    (hg : coordinate F U (hb.trans v.strict.le) i g = 1)
    (x : Space B U) (hx : x ∈ piece F B U hb i) :
    (action B U).act g.val x = x := by
  have hm : (coordinate F B hb i g).val ∈ B.factor U := by
    rw [← B.kernel U v.strict.le,MonoidHom.mem_ker]
    exact (passage B U hb (F.factor i g)).trans (congrArg Subtype.val hg)
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [coordinate_act F B U hb i g x hx,mul_assoc,
    setLike_mul_comm x.toMul.property hm,inv_mul_cancel_left]

end GI.Faithful.Ordinary.Elementary.Slots
