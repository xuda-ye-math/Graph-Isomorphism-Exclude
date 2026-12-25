module

public import GIMachine.Quartic.Solvable.Scale.Header

@[expose] public section

/-!
# Width of the transport continuations

The split saves the original packet together with its cut. The return
keeps only the lower command and the representative. A partial batch
also records the entire transversal, the next index, and every reply
already received.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scale

open GI.FiniteAlgebra.Dispatch GI.Tables

set_option maxHeartbeats 600000 in
theorem join {F : Frame} {c : Cost.Capacity F.P} {h : ℕ} (fit : Cost.Fits c F.N h)
    (w : F.N.G) (low : Bits) (hl : low.length ≤ (base F.p c.b c.g)^20) :
    (Control.join F w low).length ≤ (base F.p c.b c.g)^50 := by
  have h₂ := two F.p c.b c.g
  have hn := degree fit
  have hw := Size.permutation hn (F.act w)
  have hm : (Control.restore F w low).length ≤ (base F.p c.b c.g)^23 := by
    simp only [Control.restore,List.length_append,Codec.nat_length]
    have limb := Size.plus h₂ (Affine.frame_bound h₂ hl) (Size.plus h₂ (Size.one hn) hw)
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 6 ≤ 7) hm) (by decide)

variable {X : Job} {c : Cost.Capacity X.P} {h : ℕ} (fit : Cost.Fits c X.N h)

include fit

set_option maxHeartbeats 600000 in
theorem split (C : X.N.Cut) (hc : C.rows.length ≤ X.N.width) (j : ℕ) (hj : j ≤ 2)
    (high : Bits) (hu : high.length ≤ (base X.p c.b c.g)^20) :
    (Control.split X C j high).length ≤ (base X.p c.b c.g)^50 := by
  have h₂ := two X.p c.b c.g
  have hj' := Size.add h₂ (Size.one (hj.trans h₂)) (Size.one ((by decide : 1 ≤ 2).trans h₂))
  have hm : (Control.divide X C j high).length ≤ (base X.p c.b c.g)^23 := by
    simp only [Control.divide,List.length_append,Codec.nat_length]
    have limb := Size.plus h₂ (Affine.frame_bound h₂ hu) (Size.plus h₂ hj'
      (Size.plus h₂ (Affine.frame_bound h₂ (packet fit)) (rows (F := X.toFrame) fit C.rows hc)))
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 5 ≤ 7) hm) (by decide)

set_option maxHeartbeats 700000 in
theorem scan (s ws : List X.N.G) (hs : s.length ≤ c.g)
    (hw : ws.length ≤ (base X.p c.b c.g)^29)
    (header : Bits) (hh : header.length ≤ (base X.p c.b c.g)^16)
    (z : X.N.G → Option (GeneratorCoset (listGroup s)))
    (short : ∀ w b, z w = some b → b.generators.length ≤ Nat.card X.P * Nat.card X.P)
    (i : ℕ) (hi : i ≤ ws.length) :
    (Control.scan X s ws header z i).length ≤ (base X.p c.b c.g)^50 := by
  have h₂ := two X.p c.b c.g
  have hi' := Size.plus h₂ (hi.trans hw) (Size.one ((by decide : 1 ≤ 2).trans h₂))
  have hp : (ws.take i).length ≤ (base X.p c.b c.g)^29 := by
    rw [List.length_take]
    exact (min_le_right _ _).trans hw
  have hd := batch (F := X.toFrame) fit s (ws.take i) hp z short
  have hg := group (F := X.toFrame) fit s hs
  have hr := roster (F := X.toFrame) fit ws hw
  have hm : (Control.batch X s ws header z i).length ≤ (base X.p c.b c.g)^44 := by
    simp only [Control.batch,List.length_append,Codec.nat_length]
    have limb := Size.plus h₂ (Affine.frame_bound h₂ (packet fit))
      (Size.plus h₂ (Affine.frame_bound h₂ hg) (Size.plus h₂ (Affine.frame_bound h₂ hr)
        (Size.plus h₂ (Affine.frame_bound h₂ hh) (Size.plus h₂ hi' hd))))
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 7 ≤ 7) hm) (by decide)

end GI.RAM.First.Quartic.Inflation.Solvable.Scale
