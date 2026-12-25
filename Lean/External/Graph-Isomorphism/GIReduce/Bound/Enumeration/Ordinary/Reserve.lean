module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GIReduce.Vector.Homogeneous.Quartic.System.Decision
public import GIReduce.Vector.Homogeneous.Quartic.System.Relative

@[expose] public section

/-!
# Restriction searches and terminal answers at the enumeration price
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure TerminalAnswer (R : Frame j) (t : Raised.Plan)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (y : N.VectorPair) where
  body : R.ShortProgram t.rules N.Raw
  valid : ∀ f, ValidShort f body → y.Good (body.run f)
  localCost : ∀ f, body.localCost f ≤ localWork t.other j
  requests : ∀ f, (body.requests f).length ≤ localCalls t.other j

def TerminalAnswer.action {y : N.VectorPair} (D : TerminalAnswer R t N y)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a)) :
    Branch.Action go (localWork t.other j) (localCalls t.other j) where
  body := D.body.bind fun a => .done (finish a)
  visits _ := []
  valid f hf _ := by
    unfold ValidShort at hf
    rw [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact sound _ (D.valid f hf)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero]
    exact D.localCost f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact D.requests f
  balanced _ := (Mixed.family R e X).terminal z

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure VectorDecision (A : Relative N u w v) (limit : ℕ) where
  outcome : Split.Decision A.linear A.top.ker d u
  cost : ℕ
  priced : cost ≤ limit

abbrev SplitCase (R : Frame j) (t : Raised.Plan) (e : ℕ) (X : Tariff.Auxiliary.{i}) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → A.profile.mass ≤ 2 * R.maxLog →
    ∀ (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z),
      (Mixed.family R e X).label z = A.profile.label →
      (Mixed.family R e X).mass z = A.profile.mass →
      ∀ (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e X).Reply z),
        (∀ a, y.Good a → (Mixed.family R e X).Good z (finish a)) →
        Split.Branch A.linear A.top.ker →
        Branch.Action go (localWork t.other j) (localCalls t.other j)

def charged (hd : 5 ≤ d) (h : Mixed.Budget t e)
    {z : (Mixed.family R e X).Node} (go : Mixed.Respond R t e X z)
    (cost : ℕ) (hp : cost ≤ localWork t.other j)
    (D : Branch.Action go (localWork t.other j) (localCalls t.other j)) :
    Branch.Action go (work t j) (calls t j) where
  body := .charge cost D.body
  visits := D.visits
  valid := D.valid
  localCost f := by
    have hf : cost + localWork t.other j ≤ work t j := by
      have := stage_work hd h j
      omega
    dsimp only [Query.localCost]
    exact (Nat.add_le_add_left (D.localCost f) cost).trans
      ((Nat.add_assoc _ _ _).symm.le.trans (Nat.add_le_add_right hf _))
  requests f := (D.requests f).trans
    (Nat.add_le_add_right ((stage_calls h j).trans (Nat.div_le_self _ _)) _)
  balanced := D.balanced

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.Reserve

open GI.Bound

variable {d : ℕ}

def size (t : Raised.Plan) := (Monomial.mk 0 39).substitute (OrbitSolver.domain t)

theorem size_eval (t : Raised.Plan) (j : Internal d) :
    (size t).eval (Scales.mk d).P j.measure = vectorSize t j := by
  rw [size,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  rfl

theorem substitute (hd : 5 ≤ d) (t : Raised.Plan) (j : Internal d) (a : Monomial) :
    a.eval (GI.Enumeration.workScale d) (vectorSize t j) ≤
      (a.substitute (size t).asWork).eval (GI.Enumeration.workScale d) j.measure := by
  rw [Monomial.substitute_eval,← size_eval]
  exact a.mono_size _ (((size t).work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) _).trans (GI.Enumeration.old_eval_le hd _ _))

def testCost (t : Raised.Plan) (find : Monomial) :=
  (find.plus ⟨0,96⟩).substitute (size t).asWork

theorem test_bound (hd : 5 ≤ d) (t : Raised.Plan) (j : Internal d)
    (find : Monomial) (hn : 2 ≤ vectorSize t j) :
    find.eval (GI.Enumeration.workScale d) (vectorSize t j) + (vectorSize t j)^96 ≤
      (testCost t find).eval (GI.Enumeration.workScale d) j.measure := by
  apply le_trans _ (substitute hd t j (find.plus ⟨0,96⟩))
  have h := Monomial.plus_eval find ⟨0,96⟩ (GI.Enumeration.work_pos d) hn
  simpa only [Monomial.eval,pow_zero,one_mul] using h

def extra (t : Raised.Plan) (find : Monomial) (q : Rules) : Rules :=
  {q with prices := {q.prices with work := q.prices.work.plus (testCost t find)}}

def fund (t : Raised.Plan) (find : Monomial) (q : Rules) : Raised.Plan :=
  {t with other := t.other.pool (extra (Coverage.prepare t) find q)}

/-- All comparisons here are uniform in the eventual input frame. -/
structure Grants (t : Raised.Plan) (find : Monomial) (q : Rules) (j : Internal d) : Prop where
  permitted : Raised.Late.Fits j q t.other
  terminal : localWork q j ≤ localWork t.other j
  test : (testCost t find).eval (GI.Enumeration.workScale d) j.measure ≤ localWork t.other j

theorem supply (t : Raised.Plan) (find : Monomial) (q table top : Rules) (j : Internal d) :
    Grants (Coverage.plan (fund t find q) table top) find q j := by
  let b := extra (Coverage.prepare t) find q
  let r := Coverage.plan (fund t find q) table top
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := GI.Enumeration.work_pos d
  have old : Raised.Late.Fits j q b :=
    ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,
      (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos h2),le_rfl⟩
  have inside : Raised.Late.Fits j b r.other :=
    (Raised.Late.Fits.right j t.other b).trans
      (Coverage.retained (Coverage.prepare (fund t find q)) table top j)
  have hw : localWork b j ≤ localWork r.other j := by
    apply le_trans _ ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2))
    exact (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hf h2)
  refine ⟨old.trans inside,?_,?_⟩
  · exact ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2)).trans hw
  · exact ((Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hf h2)).trans hw

end GI.Faithful.Ordinary.Frame.Enumeration.Reserve

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Vector.Homogeneous

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure Restriction (A : Relative N u w v) (limit : ℕ) where
  test : A.Test
  cost : ℕ
  priced : cost ≤ limit

def Restriction.decide (hd : 5 ≤ d) (budget : Reserve.Grants t find q j)
    (A : Relative N u w v) (hn : N.Bounds (vectorSize t j))
    (a : Restriction A (find.eval (GI.Enumeration.workScale d) (vectorSize t j))) :
    VectorDecision A (localWork t.other j) where
  outcome := A.decideSystem a.test
  cost := a.cost + A.testPrice a.test
  priced := (Nat.add_le_add a.priced (A.test_price a.test hn)).trans
    ((Reserve.test_bound hd t j find ((by decide : 2 ≤ 16).trans hn.large)).trans budget.test)

end GI.Faithful.Ordinary.Frame.Enumeration
