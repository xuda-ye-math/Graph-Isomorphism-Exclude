module

public import GIReduce.Bound.Ordinary.Enlarge.Ticket

@[expose] public section

/-!
# Width of the paired expansion

One width W bounds both action degrees and the number of rows.
Input generator lists are allowed to have W² entries. The
uncompressed generating lists in the enlarged group are bounded
before any diagonal test or recursive restoration.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

open GI.Service GI.Tables.Size

variable {W : ℕ} (hw : 2 ≤ W) (hm : m ≤ W) (hs : s ≤ W) (hk : k ≤ W)
    (hg : x.generators.length ≤ W^2)

include hw hm hs hg

theorem roots_size : x.roots.length ≤ W^5 := by
  simp only [roots,Service.fullList,Service.liftList_length]
  exact (x.input.lift_size _).trans (plus hw hg
    (mul (plus hw (one hs) (one hm)) (plus hw (one hm) (one hs))))

include hk

theorem pieces_size : x.pieces.length ≤ W^6 := by
  have h := Query.flatMap_length_le (List.finRange k) x.partList (W^5) (by
    intro i _
    rw [partList,List.length_map]
    exact x.roots_size hw hm hs hg)
  rw [List.length_finRange] at h
  exact h.trans (mul (one hk) (le_refl _))

theorem complete_size : x.complete.length ≤ W^7 := by
  rw [complete,List.length_append,lifts,List.length_map]
  exact plus hw (x.pieces_size hw hm hs hk hg) hg


end GI.Faithful.Linked.Presented

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

open GI.Tables.Size

variable {W : ℕ} (hw : 16 ≤ W) (hm : m ≤ W) (hs : s ≤ W) (hk : k ≤ W) (hn : n ≤ W)
    (ha : A.generators.length ≤ W^2) (hb : B.generators.length ≤ W^2)
    (hq : x.numbered.gens.length ≤ W^2)

include hw hm hs hk ha hb

theorem pair_size : (A.pairNumbered B).gens.length ≤ W^8 := by
  have h := (by decide : 2 ≤ 16).trans hw
  rw [A.pair_length]
  exact plus h (A.E.complete_size h hm hs hk (A.size.le.trans ha))
    (B.E.pieces_size h hm hs hk (B.size.le.trans hb))

include hn hq in
theorem diagonal_size : (A.diagonal B).width ≤ W^8 := by
  have h := (by decide : 2 ≤ 16).trans hw
  have e := one (show 1 ≤ W by omega)
  have l := plus h (one hs) (one hn)
  apply ((A.diagonal B).diagonal 1 1).width_le
  · exact hw.trans (Nat.le_self_pow (by decide) _)
  · exact up h (plus h (plus h l l) e) (by decide)
  · exact up h (plus h (one hs) e) (by decide)
  · exact up h (plus h (one hk) e) (by decide)
  · exact up h (plus h (mul (one hn) (one hn)) e) (by decide)
  · exact A.pair_size B hw hm hs hk ha hb
  exact up h hq (by decide)

end GI.Faithful.Linked.Presented.Side
