module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Split
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Homogeneous

@[expose] public section

/-!
# A homogeneous vector request can only emit valid attachments

Correctness of the callback answers is enough for this statement.
The induction over the global path will supply precisely that fact.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}}

theorem splitCase_meets (inc : (vectors R t e).Inclusion X)
    (aux : (fullAttachments R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e)
    {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a))
    (T : Split.Branch A.linear A.top.ker) (f : R.ShortAnswers t.rules)
    (hf : ∀ x : R.Request t.rules, x.val.Good (f x))
    (hg : ∀ w, (Mixed.family R e X).Good ((Mixed.family R e X).next z w) ((go w).run f))
    (ok : X.Job → Prop)
    (hvec : ∀ x : Child R t e, (N.points.Nodup → x.frame.points.Nodup) →
      (GI.Vector.Source.Sourced N.action (vectorSize t j) →
        GI.Vector.Source.Sourced x.frame.action (vectorSize t j)) → ok (inc.place x))
    (hat : ∀ a : FullAttachment R t e, a.gate → ok (aux.place a)) :
    Mixed.Meets X z ok ((splitCase inc aux models est price N A hn hr path localMass z go hl hm y
      finish sound T).visits f) := by
  let i : Fin T.b := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) T.many⟩
  have many : 2 ≤ Fintype.card (Fin T.b) := by rw [Fintype.card_fin]; exact T.many
  apply split_meets inc aux models est N A hn hr path localMass z go hl hm y finish sound T.system
    many T.primitive i (A.wide_edge T i models est (Mixed.factor_pos d e))
    (probeFragment inc models est price A T.system hn path localMass z go hl many i)
    (localWork t.other j) (localCalls t.other j) f hf hg ok hvec hat
  intro w hw
  change w ∈ [_] at hw
  rw [List.mem_singleton] at hw
  subst w
  exact hvec _ (fun h => h) (A.block_probe_sourced T.system i)

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} {hd : 5 ≤ d}

variable (S : Core t hd k) (price : Mixed.Budget t e) (grants : Reserve.Grants t find q j)
    (search : Search R t e find) (terminal : Terminal R t e)

variable {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile) (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e (family R t e hd k)).Node)
    (go : Mixed.Respond R t e (family R t e hd k) z)
    (hl : (Mixed.family R e (family R t e hd k)).label z = A.profile.label)
    (hm : (Mixed.family R e (family R t e hd k)).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e (family R t e hd k)).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e (family R t e hd k)).Good z (finish a))
    (f : R.ShortAnswers t.rules)

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

def savedProbe (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (z : (LinearSolver.jobs R t e hd k).Job) : Prop :=
  match z.data.question with
  | .preliminary b _ _ =>
    z.data.equation.source.request.task.ProbeGood z.data.frame z.data.equation.source.inside
      z.data.equation.live b
  | _ => True

def admissibleJob (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :
    (family R t e hd k).Job → Prop
  | .inl (.inl z) => savedProbe R t e hd k z
  | .inr (.inr a) => a.gate
  | _ => True

def Honest {z : (Mixed.family R e (family R t e hd k)).Node}
    (go : Mixed.Respond R t e (family R t e hd k) z) (f : R.ShortAnswers t.rules) : Prop :=
  (∀ x : R.Request t.rules, x.val.Good (f x)) ∧
  ∀ w, (Mixed.family R e (family R t e hd k)).Good
    ((Mixed.family R e (family R t e hd k)).next z w) ((go w).run f)

theorem homogeneous_meets (honest : Honest go f) :
    Mixed.Meets (family R t e hd k) z (admissibleJob R t e hd k)
      ((homogeneous S price grants search terminal N A hn hr path localMass z go hl hm
        y finish sound).visits f) := by
  dsimp only [homogeneous,service,charged]
  split
  · exact Mixed.meets_nil
  · rename_i b _
    exact splitCase_meets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.branch f
      honest.1 honest.2 _ (fun _ _ _ => True.intro) (fun _ h => h)

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared
