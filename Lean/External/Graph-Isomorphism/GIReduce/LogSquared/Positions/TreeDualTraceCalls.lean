module

public import GIReduce.LogSquared.Positions.TreeDualRootBudget

@[expose] public section

/-!
# Charge the guarded request list with its actual endpoints and repetitions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open FrameTree FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {z : Limits} {v : Instance p Y z} {D : Setup v}

structure Charges (v : Instance p Y z) (D : Setup v) where
  terminal : v.q.H → ℕ
  residual : ∀ g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t,
    g.sub.group = D.selected v g.c → ℕ

abbrev Descending (v : Instance p Y z) (D : Setup v) :=
  ∀ j : (D.front v).Job, (D.next v j).d ≤ v.d → (D.next v j).P.rank < v.P.rank → ℕ

def Charges.call (c : Charges v D) (below : Descending v D) :
    Subtype (D.Admissible v) → ℕ
  | ⟨⟨.inl g,_⟩,_⟩ => c.terminal g
  | ⟨⟨.inr (.inl j),h⟩,_⟩ => below j (h.1.trans (D.U.size v).le) h.2
  | ⟨⟨.inr (.inr j),_⟩,h⟩ => c.residual j h.2

variable (main : CFSG) (a : Endpoints v D) (f : D.Smaller v)

def guardedCalls :=
  let go := fun j hd hr => (D.next v j).restore (f j hd hr).log
  (@guarded _ _ _ (D.Admissible v) (D.checkable v) (D.plan v main)).requests
    (fun i => (D.handle v a go i).value)

def Charges.node (c : Charges v D) (below : Descending v D) :=
  v.d^2 + ((guardedCalls main a f).map (c.call below)).sum

theorem guarded_events (hp : 0 < v.d) :
    (D.exactRun v a main hp f).log.events =
      .enter v :: (guardedCalls main a f).flatMap
        (fun j => (D.handle v a (fun i hd hr => (D.next v i).restore (f i hd hr).log) j).events) :=
  congrArg (Event.enter v :: ·) (walk_events (D.handle v a (fun i hd hr =>
    (D.next v i).restore (f i hd hr).log))
    (@guarded _ _ _ (D.Admissible v) (D.checkable v) (D.plan v main)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

