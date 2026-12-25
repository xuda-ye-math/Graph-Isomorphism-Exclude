module

public import GIReduce.LogSquared.Positions.BlockMotionSupport
public import GIReduce.LogSquared.Positions.BlockCenters

@[expose] public section

/-!
# Transport of individual fields, including inversion and the composition law
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace FieldAction
variable {I H : Type} [Group H] {K : I → Type} [∀ i, Field (K i)]
    (C : FieldAction K H)
    [DecidableEq I]

def action : RightAction H I where
  act i g := (C.exists_hit i g).choose
  act_one i := (C.exists_hit i 1).choose_spec.target (C.hit_one i)
  act_mul i g h := (C.exists_hit i (g*h)).choose_spec.target
    ((C.exists_hit i g).choose_spec.trans (C.exists_hit _ h).choose_spec)

variable {C} {g h : H} {i j l : I}

theorem hit_iff : C.action.act i g = j ↔ C.Hits i j g :=
  ⟨fun e => e ▸ (C.exists_hit i g).choose_spec,
    (C.exists_hit i g).choose_spec.target⟩

def Hits.arrow (a : C.Hits i j g) : K i ≃+* K j where
  toFun x := C.send g (Pi.single i x) j
  invFun y := C.send g⁻¹ (Pi.single j y) i
  left_inv x := by
    dsimp only
    rw [a.reverse.read,← C.mul,mul_inv_cancel,C.id,Pi.single_eq_same]
  right_inv y := by
    dsimp only
    rw [a.read,← C.mul,inv_mul_cancel,C.id,Pi.single_eq_same]
  map_add' x y := by rw [Pi.single_add,map_add,Pi.add_apply]
  map_mul' x y := by rw [Pi.single_mul,map_mul,Pi.mul_apply]

theorem Hits.compose (a : C.Hits i j g) (b : C.Hits j l h) (x : K i) :
    (a.trans b).arrow x = b.arrow (a.arrow x) := by
  change C.send (g*h) (Pi.single i x) l =
    C.send h (Pi.single j (C.send g (Pi.single i x) j)) l
  rw [b.read,C.mul]

variable (p : ℕ) [Fact p.Prime] [∀ i, Algebra (ZMod p) (K i)]

def Hits.prime (a : C.Hits i j g) : K i ≃ₐ[ZMod p] K j where
  __ := a.arrow
  commutes' x := DFunLike.congr_fun (RingHom.ext_zmod
    (a.arrow.toRingHom.comp (algebraMap _ _)) (algebraMap (ZMod p) (K j))) x

def install (C : FieldAction K H) [∀ i, Finite (K i)] : Centers (ZMod p) H I where
  W := C.action
  K := K
  arrow _ _ _ e := (hit_iff.mp e).prime p
  compose _ _ _ _ _ a b := by
    apply AlgEquiv.ext
    exact (hit_iff.mp a).compose (hit_iff.mp b)
  one i := by
    apply AlgEquiv.ext
    intro x
    change C.send 1 (Pi.single i x) i = x
    rw [C.id,Pi.single_eq_same]

end FieldAction

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

