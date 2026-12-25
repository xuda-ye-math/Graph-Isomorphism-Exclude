module

public import GIReduce.Bound.LogSquared.Wide.Pieces
public import GIReduce.Bound.LogSquared.Wide.Recover

@[expose] public section

/-!
# Remaining services at an ordinary address

There are three kinds of problems. The first compares the shortened
early alphabets. The second compares the two independent late covers.
The third answers one simple affine task on its recorded interval.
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

abbrev First (H : Frame v) (ht : H.Exact) (R : Frame j) (c : Rules) (w u work calls : ℕ) :=
  let s := H.earlyStage ht
  ∀ z, Comparison (Rows.left s z) (Rows.right s z) (Rows.shift s z) R c w u work calls

abbrev Later (F : Frame g) (ht : F.Exact) (work calls : ℕ) :=
  let s := F.lateStage ht
  ∀ z, Expanded go s z (s.joined z main.factors main.outer_estimates) work calls

abbrev Equation (F : Frame g) (work calls : ℕ) :=
  ∀ q : Affine.Raw.Item F hd, Fragment go q.Reply q.Good
    (q.Inside (F.partSlice (some false)) F.leftover) 0 (Nat.clog 2 q.order) work calls

structure Pending (work calls : ℕ) where
  first : First y.frame y.exact R c w u work calls
  later : Later go main y.frame y.exact work calls
  copied : ∀ z, Later go main (y.frame.originalFrame z) (y.frame.original_top y.exact z) work calls
  affine : Equation go hd y.frame work calls
  twice : ∀ z, Equation go hd (y.frame.originalFrame z) work calls

def widthWork (fee work extra : ℕ) := 4*fee + work + 2*extra

open GI.Faithful.Linked
variable {go main hd}

def pendingUpper (go : Respond R e X c w u (Sum.inl y)) (main : GI.CFSG) (hd : 5 ≤ d)
    (r : Reserve R e c u) (fee a work calls : ℕ) {l : ℕ}
    (h : y.frame.UpperEdge H l) (hl : l ≤ 4) :
    Fragment go v.Reply v.Good True H.taskMass 0
      (widthWork fee work (returnCost j e a)) (calls+2) :=
  (restore go main r (upper_child h hl) hd a).price (by unfold widthWork; omega) (by omega)

def Pending.early (S : Pending go main hd work calls) (r : Reserve R e c u)
    (he : ShortClass.degreePower+1 ≤ e) (fee a : ℕ)
    (z : GeneratorCoset (y.job.cover.group × y.job.cover.group)) :
    let s := y.frame.earlyStage y.exact
    Fragment go (Answer (s.G z × s.G z)) (fun b => values b = s.goal z)
      True (2*(20480*y.frame.activeMass false)) 0
      (widthWork fee work (returnCost j e a)) (calls+2) :=
  Rows.fragment main (S.first z) (fun q =>
    restore go main r (row_child main he _ _ q) hd a) fee

end Track
end GI.LogSquared.Wide
end
