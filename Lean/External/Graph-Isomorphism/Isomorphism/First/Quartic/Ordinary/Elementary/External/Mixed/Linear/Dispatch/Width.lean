module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Capacity

@[expose] public section

/-!
# Row packet and command sizes

All recursive jobs use the original prime, test-width bound and
numbered permutation degree. Both generating lists are bounded
by the extra row allowance in the root reserve.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula GI.FiniteAlgebra.Dispatch.Cost
open GI.Tables

namespace SizeBound

open Solvable.Scale (two base le_p le_g le_b succ_p degree width tag_size)

theorem size (X : Job) {n : ℕ} (hn : 2 ≤ n) (hp : X.p+1 ≤ n) (hm : X.n+1 ≤ n)
    (hw : X.N.width+1 ≤ n) (hg : X.N.gens.length ≤ n) (hlists : X.counts ≤ n)
     : X.packet.length ≤ n^16 := by
  have hc : X.p ≤ n := by omega
  have hr : X.N.coords.gens.length ≤ n := (le_max_left _ _).trans ((Nat.le_succ _).trans hw)
  have ht : X.N.coords.tests.length+1 ≤ n :=
    (Nat.succ_le_succ (le_max_right _ _)).trans hw
  have hl : X.N.coords.tests.length ≤ n := by omega
  have perm := Size.list (Codec.permutation X.n) (X.N.gens.map X.act) hn
    (Size.one (by rw [List.length_map]; exact hg)) (by decide : 1 ≤ 2)
    (fun g _ => Size.permutation hm g)
  have basis := Affine.rows_bound X.N.coords hn hc hl _ hr
  have left := Affine.rows_bound X.N.coords hn hc hl X.request.rs
    ((Nat.le_add_right _ _).trans hlists)
  have right := Affine.rows_bound X.N.coords hn hc hl X.request.ts
    ((Nat.le_add_left _ _).trans hlists)
  have acts := X.toFrame.matrices_size hn hc ((Nat.le_succ _).trans hw) hg
  simp only [Job.packet,List.length_append,Codec.nat_length]
  have limb := Size.plus hn (Size.one hp) (Size.plus hn (Size.one hm) (Size.plus hn (Size.one ht)
    (Size.plus hn (Affine.frame_bound hn perm) (Size.plus hn (Affine.frame_bound hn basis)
      (Size.plus hn (Affine.frame_bound hn acts)
        (Size.plus hn (Affine.frame_bound hn left) right))))))
  exact Size.up hn limb (by decide)

variable {X : Job} {c : Capacity X.P} {h : ℕ} (e : Reserve X c h)

include e

theorem packet : X.packet.length ≤ (Scale.base X.p c.b c.g)^16 :=
  size X (two _ _ _) (succ_p _ _ _) (degree (F := X.toFrame) e.fit)
    (width (F := X.toFrame) e.fit) (e.fit.count.trans (le_g _ _ _))
    (e.rows.trans (le_g _ _ _))

theorem tagged (j : ℕ) (hj : j ≤ 7) :
    (tag j X.packet).length ≤ (Scale.base X.p c.b c.g)^20 :=
  Size.up (two _ _ _) (tag_size (two _ _ _) hj (packet e)) (by decide)

theorem main : (Flow.main X).length ≤ (Scale.base X.p c.b c.g)^20 := tagged e 1 (by decide)
theorem abelian : (Flow.abelian X).length ≤ (Scale.base X.p c.b c.g)^20 := tagged e 2 (by decide)
theorem scalar : (Flow.scalar X).length ≤ (Scale.base X.p c.b c.g)^20 := tagged e 4 (by decide)

theorem narrow (k : ℕ) (B : X.N.Family k) (hk : k ≤ Scale.base X.p c.b c.g)
    (hB : FamilySize c B) : (Flow.narrow X k B).length ≤ (Scale.base X.p c.b c.g)^20 := by
  have h₂ := two X.p c.b c.g
  rw [Flow.narrow,List.length_append]
  exact Size.up h₂ (Size.add h₂ (Scale.narrowHeader (F := X.toFrame) e.fit k B hk hB)
    (packet e)) (by decide)

end SizeBound

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
