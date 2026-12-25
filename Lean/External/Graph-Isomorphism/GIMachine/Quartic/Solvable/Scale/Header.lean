module

public import GIMachine.Quartic.Solvable.Scale.Batch
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Code

@[expose] public section

/-!
# Transport command headers and direct requests
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scale

open GI.FiniteAlgebra.Dispatch GI.Tables

theorem tag_size {n j m : ℕ} {w : Bits} (hn : 2 ≤ n) (hj : j ≤ 7)
    (hw : w.length ≤ n^m) :
    (Control.tag j w).length ≤ n^(max 3 m + 1) := by
  have h : j+1 ≤ n^3 := (by omega : j+1 ≤ 2^3).trans (Nat.pow_le_pow_left hn _)
  rw [Control.tag,List.length_append,Codec.nat_length]
  exact Size.plus hn h hw

theorem done (p b g : ℕ) (w : Bits) (hw : w.length ≤ (base p b g)^8) :
    (Control.done w).length ≤ (base p b g)^50 :=
  Size.up (two _ _ _) (tag_size (two _ _ _) (by decide : 0 ≤ 7) hw) (by decide)

variable {X : Job} {c : Cost.Capacity X.P} {h : ℕ} (fit : Cost.Fits c X.N h)
include fit

theorem tag (j : ℕ) (hj : j ≤ 2) :
    (Control.tag j X.packet).length ≤ (base X.p c.b c.g)^20 :=
  Size.up (two _ _ _) (tag_size (two _ _ _) (by omega : j ≤ 7) (packet fit)) (by decide)

theorem main : (Control.main X).length ≤ (base X.p c.b c.g)^20 :=
  tag fit 1 (by decide)

theorem abelian : (Control.abelian X).length ≤ (base X.p c.b c.g)^20 :=
  tag fit 2 (by decide)

theorem scalar : (Control.scalar X).length ≤ (base X.p c.b c.g)^20 :=
  Size.up (two _ _ _) (tag_size (two _ _ _) (by decide : 4 ≤ 7) (packet fit)) (by decide)

set_option maxHeartbeats 600000 in
omit fit in
theorem narrowHeader {F : Frame} {c : Cost.Capacity F.P} (fit : Cost.Fits c F.N h)
    (k : ℕ) (B : F.N.Family k) (hk : k ≤ base F.p c.b c.g) (hB : Cost.FamilySize c B) :
    (Control.narrowHeader F k B).length ≤ (base F.p c.b c.g)^16 := by
  have h₂ := two F.p c.b c.g
  have hk' := Size.add h₂ (Size.one hk) (Size.one ((by decide : 1 ≤ 2).trans h₂))
  have h₁ := Affine.frame_bound h₂ (family fit B hB)
  have hw : (Codec.nat.put k ++ Driver.frame (Family.packet F B)).length ≤
      (base F.p c.b c.g)^13 := by
    rw [List.length_append,Codec.nat_length]
    have limb := Size.plus h₂ hk' h₁
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 3 ≤ 7) hw) (by decide)

theorem narrow (k : ℕ) (B : X.N.Family k) (hk : k ≤ base X.p c.b c.g)
    (hB : Cost.FamilySize c B) : (Control.narrow X k B).length ≤ (base X.p c.b c.g)^20 := by
  have h₂ := two X.p c.b c.g
  rw [Control.narrow,List.length_append]
  exact Size.up h₂ (Size.add h₂ (narrowHeader (F := X.toFrame) fit k B hk hB)
    (packet fit)) (by decide)

end GI.RAM.First.Quartic.Inflation.Solvable.Scale
