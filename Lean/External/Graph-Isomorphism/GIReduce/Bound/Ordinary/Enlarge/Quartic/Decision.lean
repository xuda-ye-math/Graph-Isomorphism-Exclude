module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Terminal

@[expose] public section

/-!
# The charged choice between a terminal transport and a split

One structural test is run per nonzero transport. The test and
the selected branch each have a separate local allowance. Charging
the test preserves the actual requests and the list of children.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure VectorDecision (A : Relative N u w v) (limit : ℕ) where
  outcome : Split.Decision A.linear A.top.ker d u
  cost : ℕ
  priced : cost ≤ limit

abbrev VectorTest (R : Frame j) (t : Raised.Plan) (e : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → VectorDecision A (localWork t.other j)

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

def decideVector (hd : 5 ≤ d) (h : Mixed.Budget t e)
    (test : VectorTest R t e) (terminal : TerminalService R t e) (branch : SplitCase R t e X) :
    VectorService R t e X :=
  fun N A hn hr path localMass z go hl hm y finish sound =>
    let D := test N A hn hr path
    charged hd h go D.cost D.priced <|
      match D.outcome with
      | .inl C => (terminal N A C hn hr path y).action z go finish sound
      | .inr B => branch N A hn hr path localMass z go hl hm y finish sound B

end GI.Faithful.Ordinary.Frame.Quartic
