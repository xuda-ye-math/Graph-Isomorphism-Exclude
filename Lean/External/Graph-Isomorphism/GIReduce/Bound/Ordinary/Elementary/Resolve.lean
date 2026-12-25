module

public import GIReduce.Bound.Ordinary.Elementary.Whole
public import GIReduce.Bound.Ordinary.Elementary.Simple

@[expose] public section

/-!
# Routing top-only equations through ordinary requests

The nonprincipal algorithm is internal to this reduction. A
principal equation on the top uses a nonzero pair on that top
itself. Exactly the two cases with active local image can leave
an affine request. The distinguished first projection and its
subquotient data are retained for both.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a b k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates}

namespace Active

abbrev old (f : Answers F hd q k) (u : F.Request q) : u.val.Reply := f (.ordinary u)


end Active

namespace Ticket

abbrev Top (x : Call F hd k) :=
  x.request.task.leaf.job.Through (x.request.task.top F)

abbrev Principal (F : Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) :=
  ∀ (x : Call F hd k) (t : Top x), t.frame.VectorPair →
    Query (fun u : F.Request q => u.val.Reply) t.frame.Raw

variable (he : F.Exact) (s : Matching.Kit c q r j a b)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Principal F hd q k)
    (x : Call F hd k) (t : Top x)

def onTop : Active.Tree F hd q k t.frame.Raw :=
  let h := x.request.task.top_input F t x.request.large
  Query.reindex (Reply := Active.Reply) Active.ordinary
    (Available.simple t.bounded h.1 (x.request.task.top_size F he) (Available.fromKit s)
      s.service aut h.2.1 (A x t) t.job)

def branch : (w : Branch x.request.task F) → Active.Tree F hd q k w.Reply
  | .top z => onTop he s aut A x z
  | .active (.linear v hv) ha =>
    let h := x.request.task.linear_request x.request.large v hv
    Query.request (Reply := Active.Reply) (.linear x ha v hv h.1 h.2.1)
  | .active (.perfect w hn) ha => Query.request (Reply := Active.Reply) (.perfect x ha w hn)

def resolve : (y : Ticket F hd q k) → Active.Tree F hd q k y.Reply
  | .ordinary u => Query.request (Reply := Active.Reply) (.ordinary u)
  | .vector z => branch he s aut A z z.request.branch

variable (f : Active.Answers F hd q k)

def Correct (A : Principal F hd q k) (f : Active.Answers F hd q k) : Prop :=
  ∀ x t v, (∀ u ∈ (A x t v).requests (Active.old f), u.val.Good (Active.old f u)) →
    v.Good ((A x t v).run (Active.old f))

theorem top_good (hA : Correct A f)
    (hf : ∀ y ∈ (onTop he s aut A x t).requests f, y.Good (f y)) :
    t.job.Good ((onTop he s aut A x t).run f) := by
  rw [onTop,Query.reindex_run]
  rw [onTop,Query.reindex_requests] at hf
  apply Available.simple_good _ _ _ _ _ _ _ _ _ (Active.old f) s.correct s.priced (hA x t)
  exact fun u hu => hf _ (List.mem_map.mpr ⟨u,hu,rfl⟩)

theorem branch_good (w : Branch x.request.task F) (hA : Correct A f)
    (hf : ∀ y ∈ (branch he s aut A x w).requests f, y.Good (f y)) :
    w.Good ((branch he s aut A x w).run f) := by
  cases w with
  | top t => exact top_good he s aut A x t f hA hf
  | active z ha =>
    cases z with
    | linear v hv =>
      have h := x.request.task.linear_request x.request.large v hv
      exact hf (.linear x ha v hv h.1 h.2.1) (List.mem_cons_self ..)
    | perfect u hn => exact hf (.perfect x ha u hn) (List.mem_cons_self ..)

theorem resolve_good (hA : Correct A f) (y : Ticket F hd q k)
    (hf : ∀ w ∈ (resolve he s aut A y).requests f, w.Good (f w)) :
    y.Good ((resolve he s aut A y).run f) := by
  cases y with
  | ordinary u => exact hf (.ordinary u) (List.mem_cons_self ..)
  | vector z => exact branch_good he s aut A z f z.request.branch hA hf

end Ticket
end GI.Faithful.Ordinary.Elementary.Completion
