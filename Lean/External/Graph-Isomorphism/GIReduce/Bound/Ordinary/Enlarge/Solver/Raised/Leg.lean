module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Focused

@[expose] public section

/-!
# Uniform bounds for each of the nine structural request shapes

Both late and active calls retain their original guards. Every
positive ordinary request has a concrete port and every terminal
request is sent directly in the original short language.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

variable (h : R.Raised F p e) 
    {ht : F.Exact} {hd : 5 ≤ d} (H : OrdinaryPorts B x F ht hd)


structure Kit (a : ℕ) (r : Tables.Rates) (p : Monomial) (e : ℕ) (c : Rules)
    (j : Internal d) where
  order : ExceptionalOrder.{0} d a
  models : GI.CFSG.Factors
  tables : Tables.Reduction r d
  correct : tables.Correct
  priced : tables.Priced
  grant : Grant a p e r c j

def oneWork (j u : Internal d) (a : ℕ) (r : Tables.Rates) (p : Monomial) (work : ℕ) :=
  work + (4*fee u a r.operation + (comparisonWork a p r).eval (Scales.mk d).F j.measure +
    2*(exitWork a r.operation).eval (Scales.mk d).F u.measure)

def oneCalls (j : Internal d) (a : ℕ) (r : Tables.Rates) (p : Monomial) (calls : ℕ) :=
  calls + ((comparisonCalls a p r).eval (Scales.mk d).P j.measure + 2)

abbrev Leg {k : ℕ} (work calls : ℕ) (q : F.Remaining ht hd k) :=
  Branch.Fragment go q.Reply q.Good q.Inside q.allowance q.equations work calls

namespace Kit

variable {go} (K : Kit a r p e c j) {k : ℕ}
    (D : RemainingCases go F ht hd k work calls)
    (T : TopService R F c hd k work calls)
    (V : ∀ z : GeneratorCoset F.Fiber, TopService R (F.originalFrame z) c hd k work calls)

def upperPiece {v : Internal d} (G : Frame v) {m : ℕ}
    (edge : F.UpperEdge G m) (hc : m ≤ 4) (work calls : ℕ) :
    Branch.Fragment go v.Reply v.Good True G.taskMass 0
      (oneWork j u a r p work) (oneCalls j a r p calls) :=
  (upper go h K.grant H G edge hc).price (by unfold oneWork; omega) (by unfold oneCalls; omega)

def pick : ∀ q : F.Remaining ht hd k,
    Leg go (oneWork j u a r p work) (oneCalls j a r p calls) q
  | .direct (.layer .upper) => K.upperPiece h H F.direct F.direct_edge (by decide) work calls
  | .direct (.layer (.paired w y)) =>
    K.upperPiece h H _ (F.paired_edge ((F.lateStage ht).pack w y)) (by decide) work calls
  | .direct (.layer (.rows w)) =>
    ((D.late w).price (Nat.le_add_right _ _) (Nat.le_add_right _ _)).adapt
      (fun _ => True.intro) (Nat.le_add_left _ _) le_rfl
  | .direct (.affine q) =>
    (T.resolve D.active q).price (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | .rows w =>
    let P := focused (F.earlyStage ht) w K.order h K.grant.toBudget K.tables K.correct K.priced hd
    ((early go h K.grant H w K.order P K.models).price
      (Nat.le_add_left _ _) (Nat.le_add_left _ _)).adapt
      (fun _ => True.intro) (Nat.le_add_left _ _) le_rfl
  | .double z (.layer .upper) =>
    K.upperPiece h H _ (F.copy_direct_edge z) (by decide) work calls
  | .double z (.layer (.paired w y)) =>
    let s := (F.originalFrame z).lateStage (F.original_top ht z)
    K.upperPiece h H _ (F.copy_paired_edge z (s.pack w y)) (by decide) work calls
  | .double z (.layer (.rows w)) =>
    ((D.lateCopy z w).price (Nat.le_add_right _ _) (Nat.le_add_right _ _)).adapt
      (fun _ => True.intro) (Nat.le_add_left _ _) le_rfl
  | .double z (.affine q) =>
    ((V z).resolve (D.activeCopy z) q).price (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end Kit

end Raised

end GI.Faithful.Ordinary.Frame
