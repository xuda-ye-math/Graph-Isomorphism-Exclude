module

public import GIReduce.Bound.LogSquared.Joined.Cases
public import GIReduce.Bound.LogSquared.Joined.Fixed

@[expose] public section

/-!
# Stabilizing the two late projections

The packet rank bounds the number of restarts. The individual tests
are charged at the same root as the early diagonal comparison.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    (U : Early.Space R c w u N e) (P : TablesAt R c w u N work calls)
    (fee : ℕ) (z : Perm (F.markCount true))

def settle : Dialogue R c w u (Option (A.Ready B z)) :=
  fixed A B z (check main y entry U P fee _ (initial main y entry x ord A B z))
    (fun p => check main y entry U P fee _ (first main y entry x ord h A B ha p))
    (fun p => check main y entry U P fee _ (second main y entry x ord h A B hb p)) fee

variable (f : Inputs R c w u)

theorem settle_exact (hf : Checks f (settle main y entry x ord h A B ha hb U P fee z)) :
    (x.joinLate main.factors main.outer_estimates h A B ha hb).Concludes
      ((settle main y entry x ord h A B ha hb U P fee z).run f) :=
  fixed_exact A B z (check main y entry U P fee _ (initial main y entry x ord A B z))
    (fun p => check main y entry U P fee _ (first main y entry x ord h A B ha p))
    (fun p => check main y entry U P fee _ (second main y entry x ord h A B hb p)) fee f
    (x.joinLate main.factors main.outer_estimates h A B ha hb)
    (check_exact main y entry U P fee _ _ (x.initial_exact ord A B z))
    (fun p => check_exact main y entry U P fee _ _
      (x.firstTrial_exact ord main.factors main.outer_estimates h A B ha hb p))
    (fun p => check_exact main y entry U P fee _ _
      (x.secondTrial_exact ord main.factors main.outer_estimates h A B ha hb p)) hf

theorem settle_price :
    (settle main y entry x ord h A B ha hb U P fee z).localCost f ≤
      Iteration.count F.degree (F.markCount true) * (effort j e fee work + fee) ∧
    ((settle main y entry x ord h A B ha hb U P fee z).requests f).length ≤
      Iteration.count F.degree (F.markCount true) * count j e calls :=
  fixed_price A B z (check main y entry U P fee _ (initial main y entry x ord A B z))
    (fun p => check main y entry U P fee _ (first main y entry x ord h A B ha p))
    (fun p => check main y entry U P fee _ (second main y entry x ord h A B hb p)) fee f

end GI.LogSquared.Wide.Joined
end
