module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Width

@[expose] public section

/-!
# Bounds for the resumption packets

The quotient return retains both the original row lists and the cut.
Its representative lives on the unchanged permutation base. A partial
batch stores only a prefix of the transversal replies.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula GI.FiniteAlgebra.Dispatch.Cost
open GI.Tables

namespace SizeBound

open Solvable.Scale (two base le_p le_g le_b succ_p degree width tag_size)

variable {X : Job} {c : Capacity X.P} {h : ℕ} (e : Reserve X c h)

include e

set_option maxHeartbeats 600000 in
theorem join (C : X.N.Cut) (hc : C.rows.length ≤ X.N.width) (w : X.N.G)
    (high : Bits) (hl : high.length ≤ (Scale.base X.p c.b c.g)^20) :
    (Flow.join X C w high).length ≤ (Scale.base X.p c.b c.g)^50 := by
  have h₂ := two X.p c.b c.g
  have hn := degree (F := X.toFrame) e.fit
  have hw := Size.permutation hn (X.act w)
  have hm : (Flow.restore X C w high).length ≤ (Scale.base X.p c.b c.g)^23 := by
    simp only [Flow.restore,List.length_append]
    have cut := Scale.rows (F := X.toFrame) e.fit C.rows hc
    have limb := Size.plus h₂ (Affine.frame_bound h₂ hl) (Size.plus h₂
      (Affine.frame_bound h₂ (packet e)) (Size.plus h₂ (Affine.frame_bound h₂ cut) hw))
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 6 ≤ 7) hm) (by decide)

set_option maxHeartbeats 600000 in
theorem split (C : X.N.Cut) (hc : C.rows.length ≤ X.N.width) (j : ℕ) (hj : j ≤ 2)
    (high : Bits) (hu : high.length ≤ (Scale.base X.p c.b c.g)^20) :
    (Flow.split X C j high).length ≤ (Scale.base X.p c.b c.g)^50 := by
  have h₂ := two X.p c.b c.g
  have hj' := Size.add h₂ (Size.one (hj.trans h₂)) (Size.one ((by decide : 1 ≤ 2).trans h₂))
  have hm : (Flow.divide X C j high).length ≤ (Scale.base X.p c.b c.g)^23 := by
    simp only [Flow.divide,List.length_append,Codec.nat_length]
    have limb := Size.plus h₂ (Affine.frame_bound h₂ hu) (Size.plus h₂ hj'
      (Size.plus h₂ (Affine.frame_bound h₂ (packet e)) (Scale.rows (F := X.toFrame) e.fit C.rows hc)))
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 5 ≤ 7) hm) (by decide)

set_option maxHeartbeats 700000 in
theorem scan (s ws : List X.N.G) (hs : s.length ≤ c.g)
    (hw : ws.length ≤ (Scale.base X.p c.b c.g)^29)
    (header : Bits) (hh : header.length ≤ (Scale.base X.p c.b c.g)^16)
    (z : X.N.G → Option (GeneratorCoset (listGroup s)))
    (short : ∀ w b, z w = some b → b.generators.length ≤ Nat.card X.P * Nat.card X.P)
    (i : ℕ) (hi : i ≤ ws.length) :
    (Flow.scan X s ws header z i).length ≤ (Scale.base X.p c.b c.g)^50 := by
  have h₂ := two X.p c.b c.g
  have hi' := Size.plus h₂ (hi.trans hw) (Size.one ((by decide : 1 ≤ 2).trans h₂))
  have hp : (ws.take i).length ≤ (Scale.base X.p c.b c.g)^29 := by
    rw [List.length_take]
    exact (min_le_right _ _).trans hw
  have hd := Scale.batch (F := X.toFrame) e.fit s (ws.take i) hp z short
  have hg := Scale.group (F := X.toFrame) e.fit s hs
  have hr := Scale.roster (F := X.toFrame) e.fit ws hw
  have hm : (Flow.batch X s ws header z i).length ≤ (Scale.base X.p c.b c.g)^44 := by
    simp only [Flow.batch,List.length_append,Codec.nat_length]
    have limb := Size.plus h₂ (Affine.frame_bound h₂ (packet e))
      (Size.plus h₂ (Affine.frame_bound h₂ hg) (Size.plus h₂ (Affine.frame_bound h₂ hr)
        (Size.plus h₂ (Affine.frame_bound h₂ hh) (Size.plus h₂ hi' hd))))
    exact limb
  exact Size.up h₂ (tag_size h₂ (by decide : 7 ≤ 7) hm) (by decide)

end SizeBound

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
