module

public import Isomorphism.First.Quartic.LabelStack.Instructions
public import Isomorphism.First.Quartic.LabelStack.Problem
public import Isomorphism.First.Quartic.Restriction.Size
public import GIMachine.First.Quartic.LabelStack.Visit

@[expose] public section

/-!
# The recursive invariant and the point case

The scheme controls the number and volume of recursive calls.
Each instance starts with the same shared layer. The reserve bounds
the actual framed profile, while row counts are bounded after expansion.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic
open GI.RAM.First.Quartic.LabelStack GI.RAM.First.Quartic.Restriction
open GI.Tables GI.Tables.Label GI.Faithful

variable (D : Domain) {M K : Subgroup D.H} {I J : Type}

abbrev worker (A : Scheme D.H M K) [DecidableEq I] [DecidableEq J] :=
  A.run (I := I) (J := J) D.S D.B.r D.B.t D.B.hd

def Covers (rest : Bits) (n : ℕ) (A : Scheme D.H M K) : Prop :=
  D.B.N ≤ n → (pair D.header rest).length ≤ n → (LabelScheme.profile D.S.base A).length ≤ n →
  ∀ {I J : Type} [DecidableEq I] [DecidableEq J]
    (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J),
    L.rows.length * A.expansion ≤ n → B.rows.length * A.expansion ≤ n → Small D.B.p c →
    Trace (steps D.B) (GI.RAM.First.Quartic.LabelStack.width n)
      (start (envelope D.S.base L B c (pair D.header rest) (LabelScheme.profile D.S.base A)))
      (D.wire ((worker D A L B c).run D.B.f))
      ((worker D A L B c).requests D.B.f) (price n A.nodes (L.volume B))

variable {n : ℕ} {rest : Bits}

theorem entry_size (A : Scheme D.H M K) (hbase : D.B.N ≤ n)
    (hh : (pair D.header rest).length ≤ n) (ha : (LabelScheme.profile D.S.base A).length ≤ n)
    (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J)
    (hl : L.rows.length * A.expansion ≤ n) (hr : B.rows.length * A.expansion ≤ n)
    (hc : Small D.B.p c) :
    (start (envelope D.S.base L B c (pair D.header rest)
      (LabelScheme.profile D.S.base A))).length ≤ GI.RAM.First.Quartic.LabelStack.width n :=
  start_size hh ha (rect_size D.S.base L B c (D.B.two.trans hbase) (D.B.degree.trans hbase)
    (L.original_bound A hl) (B.original_bound A hr) hc)

theorem reply_size (A : Scheme D.H M K) (hbase : D.B.N ≤ n) [DecidableEq I] [DecidableEq J]
    (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J) :
    (D.wire ((worker D A L B c).run D.B.f)).length ≤ n^7 :=
  (D.wire_size (A.compact D.S D.B.r D.B.t D.B.hd D.B.f L B c)).trans
    (Nat.pow_le_pow_left hbase 7)

theorem Covers.point (p : Point M K) {W : ℕ} (bounded : p.BoundedBy D.B.d W)
    (listed : Fixed.Quartic.ListedLayer p.layer D.B.d) :
    Covers D (Codec.nat.put W ++ shared D.S.base p.layer) n (.point p) := by
  intro hb hh ha I J _ _ L B c hl hr hc
  let t : Terminal.TerminalInput := ⟨D,W,M,K,I,J,p,L,B,c,bounded,listed,hc⟩
  have hx := entry_size D (.point p) hb hh ha L B c hl hr hc
  have cert := Trace.done hx (initial (enter D.B) (finish D.B) (point_enter t))
  rw [worker,Scheme.run,Scheme.nodes]
  exact cert.raise (fixed_cost (D.B.two.trans hb) (L.volume_pos B) le_rfl)

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
