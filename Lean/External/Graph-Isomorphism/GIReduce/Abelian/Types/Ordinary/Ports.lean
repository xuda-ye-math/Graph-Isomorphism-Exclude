module

public import GIReduce.Abelian.Types.Ordinary.Contract
public import GIReduce.Abelian.Types.Ordinary.Compose
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Bridge

@[expose] public section

/-!
# The actual recursive addresses used by a principal equation

A comparison and a probe both use the unexpanded permutation cover.
The preliminary address includes the received probe for constructing
the chart. Its price is independent of the semantic validity of that
probe. The projected table is always discharged locally.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable {c : Rules} {r : Rates} (H : Matching.Support c r Available.extent j)
    (T : Tables.Reduction r d)

open GI.Tasks GI.Faithful.Ordinary.Frame

universe n i

variable {u : Internal d} {R : Ordinary.Frame u} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    (L : R.Bridge F C c) (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

structure LinearPorts (𝔅 : GI.Tasks.Branch.{n,i,0}) (z : 𝔅.Node) where
  compare : ∀ a : q.Label F, ∀ x y : GI.FiniteAlgebra.Solvable.part a,
    𝔅.Port z (Tables.Answer (stabilizer a)) (q.markGood F hu ha (.compare a x y,none))
      (q.vectorMass F)
  probe : ∀ a : q.Label F,
    𝔅.Port z (Tables.Answer (q.Γ F)) (q.markGood F hu ha (.probe a,none)) (q.vectorMass F)
  preliminary : ∀ b : Tables.Answer (q.Γ F), ∀ y : q.PrincipalRequest F hu ha,
    q.LinearFits F hu ha y →
      𝔅.Port z y.Reply (q.markGood F hu ha (.preliminary y,b)) (q.principalMass F)

variable (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)

abbrev MarkPart (r : Rates) (t : q.Mark F hu ha) :=
  GI.Tasks.Branch.Fragment go (q.MarkReply F hu ha t)
    (q.markGood F hu ha t) (q.markGuard F hu ha he t) (q.markMass F hu ha t) 0
    (q.markPrice F hu ha ((Available.work r).eval (Scales.mk d).F j.measure) t)
    (q.markPrice F hu ha ((Available.calls r).eval (Scales.mk d).P j.measure) t)

def tablePart (I : q.LinearTable F) (b : Tables.Answer (q.Γ F)) :
    q.MarkPart F hu ha he go r (.table I,b) :=
  GI.Tasks.Branch.Fragment.terminal go (L.lift (q.linearTable F he H T I))
    (fun f h hf => by
      rw [L.run]
      exact q.linearTable_exact F he H T I _ ht hp h (L.valid f _ hf))
    (fun f _ => by
      rw [L.cost]
      exact (q.linearTable_priced F he H T I (L.see f) hp).1)
    (fun f _ => by
      rw [L.length]
      exact (q.linearTable_priced F he H T I (L.see f) hp).2)

def comparePart (r : Rates) (a : q.Label F) (x y : GI.FiniteAlgebra.Solvable.part a) (b : Tables.Answer (q.Γ F)) :
    q.MarkPart F hu ha he go r (.compare a x y,b) :=
  GI.Tasks.Branch.Port.trim go (Linked.Input.clip (q.linearCounts F hu ha).cover)
    (fun z hz => by rw [Linked.Input.clip_eq _ hz.2]; exact hz) (A.compare a x y)

def probePart (r : Rates) (a : q.Label F) (b : Tables.Answer (q.Γ F)) :
    q.MarkPart F hu ha he go r (.probe a,b) :=
  GI.Tasks.Branch.Port.trim go (Linked.Input.clip (q.linearCounts F hu ha).cover)
    (fun z hz => by rw [Linked.Input.clip_eq _ hz.2]; exact hz) (A.probe a)

def preliminaryPart (r : Rates) (b : Tables.Answer (q.Γ F)) (y : q.PrincipalRequest F hu ha) :
    q.MarkPart F hu ha he go r (.preliminary y,b) :=
  letI : Decidable (q.LinearFits F hu ha y) := by unfold LinearFits; infer_instance
  if h : q.LinearFits F hu ha y then
    GI.Tasks.Branch.Port.trim go (Linked.Input.clip (q.principalChart F hu ha).width)
      (fun z hz hb hr => by
        rw [Linked.Input.clip_eq _ (hz hb hr).2]
        exact hz hb hr) (A.preliminary b y h)
  else
    GI.Tasks.Branch.Fragment.terminal go (.done none)
      (fun _ hh => (h hh).elim) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

end GI.Faithful.Ordinary.Elementary.Task
