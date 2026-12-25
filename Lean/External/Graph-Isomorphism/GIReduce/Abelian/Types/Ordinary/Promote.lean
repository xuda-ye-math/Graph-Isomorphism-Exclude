module

public import GIReduce.Abelian.Types.Ordinary.Equation
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Tables

@[expose] public section

/-!
# Raising the projected table to the original scope

The available group at each projected question is a subgroup of
the current top. The small-index guarantee holds for all replies.
Only the projected table needs promotion. The other ports are
already recursive addresses of the mixed parent.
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
    {p : Monomial} {e : ℕ} (scope : R.Raised F p e)
    (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

variable (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)

open Raised.TopService

theorem table_confined (I : q.LinearTable F) :
    Confined (q.linearTable F he H T I) := by
  simp only [linearTable]
  split
  · rename_i h
    exact (Confined.table T (q.table_limits F he I H h) (q.top_size F he)).bind
      (fun _ => True.intro)
  exact True.intro

def raisedTable (I : q.LinearTable F) :=
  promote scope permit (q.linearTable F he H T I) (q.table_confined F he H T I)

theorem raisedTable_short (I : q.LinearTable F) (f : R.ShortAnswers C) :
    Compact F.degree ((q.raisedTable F he H T scope permit I).run f) := by
  obtain ⟨g,hg,_⟩ := simulate scope permit f (q.linearTable F he H T I) (q.table_confined F he H T I)
  rw [raisedTable,hg]
  exact q.linearTable_short F he H T I g

def raisedTablePart (I : q.LinearTable F) (b : Tables.Answer (q.Γ F)) :
    q.MarkPart F hu ha he go r (.table I,b) := by
  have hs := fun f => simulate scope permit f (q.linearTable F he H T I) (q.table_confined F he H T I)
  apply GI.Tasks.Branch.Fragment.terminal go (q.raisedTable F he H T scope permit I)
  · intro f h hf
    obtain ⟨g,hg,_,_,hv⟩ := hs f
    rw [raisedTable,hg]
    exact q.linearTable_exact F he H T I g ht hp h (hv hf)
  · intro f _
    obtain ⟨g,_,hc,_⟩ := hs f
    rw [raisedTable,hc]
    exact (q.linearTable_priced F he H T I g hp).1
  intro f _
  obtain ⟨g,_,_,hl,_⟩ := hs f
  rw [raisedTable,hl]
  exact (q.linearTable_priced F he H T I g hp).2

def raisedSeries : GI.Tasks.Branch.Series go (q.MarkReply F hu ha) where
  good := q.markGood F hu ha
  guard := q.markGuard F hu ha he
  mass := q.markMass F hu ha
  work := q.markPrice F hu ha ((Available.work r).eval (Scales.mk d).F j.measure)
  calls := q.markPrice F hu ha ((Available.calls r).eval (Scales.mk d).P j.measure)
  part
    | (.compare a x y,b) => q.comparePart F hu ha he go A r a x y b
    | (.probe a,b) => q.probePart F hu ha he go A r a b
    | (.table I,b) => q.raisedTablePart F hu ha he H T scope permit go ht hp I b
    | (.preliminary y,b) => q.preliminaryPart F hu ha he go A r b y

theorem raisedSeries_short (f : R.ShortAnswers C) (I : q.LinearTable F) :
    Compact F.degree
      ((q.raisedSeries F hu ha he H T scope permit go A ht hp).answer f (.table I,none)) :=
  q.raisedTable_short F he H T scope permit I f

end GI.Faithful.Ordinary.Elementary.Task
