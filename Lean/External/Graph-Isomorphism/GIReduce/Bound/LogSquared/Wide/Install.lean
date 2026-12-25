module

public import GIReduce.Bound.LogSquared.Wide.Pending

@[expose] public section

/-!
# Installing the ordinary action at each reached address

All upper and restoration calls are resolved internally. The two
late copies have the same prices but keep distinct input frames.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}
variable {g : Internal d} {F : Frame g} {X : Tariff.Auxiliary.{i}}
    (go : Respond R e X c w u (Sum.inl y)) (main : GI.CFSG)
    (hd : 5 ≤ d) {work calls : ℕ}

def latePiece (r : Reserve R e c u) (he : ShortClass.degreePower+1 ≤ e) (fee a : ℕ)
    (ht : F.Exact) (entry : y.frame.Entry F) (L : Later go main F ht work calls)
    (z : GeneratorCoset (g.cover.group × g.cover.group)) :
    let s := F.lateStage ht
    Fragment go (Stage.Job.rows (s := s) z).Reply (Stage.Job.rows (s := s) z).Good
      True (2*(20480*F.activeMass true)) 0 (widthWork fee work (returnCost j e a)) (calls+2) :=
  let s := F.lateStage ht
  (recover go main r hd (Nat.lt_of_lt_of_le (Nat.succ_pos _) he) entry fee a s z
    (s.joined z main.factors main.outer_estimates) (L z)).price (by unfold widthWork; omega) le_rfl

namespace Pending
variable {go main hd}

def choose (S : Pending go main hd work calls) (r : Reserve R e c u)
    (he : ShortClass.degreePower+1 ≤ e) (fee a : ℕ) : ∀ q : y.frame.RawRemaining y.exact hd,
    Pieces.Leg go (widthWork fee work (returnCost j e a)) (calls+2) q
  | .direct (.layer .upper) =>
    pendingUpper go main hd r fee a work calls y.frame.direct_edge (by decide)
  | .direct (.layer (.paired z t)) =>
    pendingUpper go main hd r fee a work calls
      (y.frame.paired_edge ((y.frame.lateStage y.exact).pack z t)) (by decide)
  | .direct (.layer (.rows z)) =>
    (latePiece go main hd r he fee a y.exact y.frame.direct_entry S.later z).adapt
      (fun _ => True.intro) (Nat.le_add_left _ _) le_rfl
  | .direct (.affine q) =>
    (S.affine q).price (by unfold widthWork; omega) (Nat.le_add_right _ _)
  | .rows z =>
    (S.early r he fee a z).adapt (fun _ => True.intro) (Nat.le_add_left _ _) le_rfl
  | .double z (.layer .upper) =>
    pendingUpper go main hd r fee a work calls (y.frame.copy_direct_edge z) (by decide)
  | .double z (.layer (.paired t l)) =>
    let s := (y.frame.originalFrame z).lateStage (y.frame.original_top y.exact z)
    pendingUpper go main hd r fee a work calls (y.frame.copy_paired_edge z (s.pack t l)) (by decide)
  | .double z (.layer (.rows t)) =>
    (latePiece go main hd r he fee a (y.frame.original_top y.exact z)
      (y.frame.duplicate_entry z) (S.copied z) t).adapt
      (fun _ => True.intro) (Nat.le_add_left _ _) le_rfl
  | .double z (.affine q) =>
    (S.twice z q).price (by unfold widthWork; omega) (Nat.le_add_right _ _)

def action (S : Pending go main hd work calls) (r : Reserve R e c u)
    (he : ShortClass.degreePower+1 ≤ e) (fee a : ℕ) : Action go
    (Pieces.setupCost y.job fee + (7+6*y.frame.taskMass)*widthWork fee work (returnCost j e a))
    ((7+6*y.frame.taskMass)*(calls+2)) :=
  Pieces.action fee (S.choose r he fee a) rfl rfl rfl (fun _ h => h)

end Pending
end Track
end GI.LogSquared.Wide
end
