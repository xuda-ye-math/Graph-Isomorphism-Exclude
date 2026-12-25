module

public import Isomorphism.LogSquared.LightRAM.Job
public import GIReduce.Vector.Weights.Enumeration.Start

@[expose] public section

/-! # Keep the original scale and the exact initial weighted track -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive BudgetTest Module
open Vector.Enumeration

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    (N : Node.{0} G ι P F t) (s : Scales) (hi : Function.Injective N.R.domain.anchor)
    (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
    (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)

def nativeGuide : Guide ι P t where
  W := Vector.makePlan N s N.localWidths hd (Sizes.of_gamma hg) hD hp ht ht'
  finiteZ := N.finiteX
  size := rfl
  anchor := ⟨N.R.domain.anchor,hi⟩
  width := N.width N.localWidths

theorem native_match :
    (nativeGuide N s hi hd hg hD hp ht ht').Matches N
      (Vector.initial N s hd hg hD hp ht ht').T :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem native_weight :
    (nativeGuide N s hi hd hg hD hp ht ht').weight = Vector.omegaWeight N := rfl

theorem depth_room {m u : ℕ} (hm : m ≤ u) (hu : 5 ≤ u) :
    height m < (Nat.clog 2 (u+2))^2 := by
  let r := Nat.clog 2 (u+2)
  have h : u+2 ≤ 2^r := Nat.le_pow_clog (by decide) _
  have he : 1 < r := by
    by_contra! hl
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    omega
  have hsmall := height_of_lt (by omega : 0 < r) (by omega : m < 2^r)
  change height m < r^2
  nlinarith

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
