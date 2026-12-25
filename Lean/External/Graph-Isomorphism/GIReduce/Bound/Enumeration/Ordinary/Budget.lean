module

public import GIReduce.Bound.Enumeration.Ordinary.Reserve
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GIReduce.Abelian.Types.Ordinary.Quartic.Prepared
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative

@[expose] public section

/-!
# Preparing a cyclic preimage and reserving the terminal allowance
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {find : Monomial} {q : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure Choice (A : Relative N u w v) (limit : ℕ) where
  test : A.PreparedTest
  cost : ℕ
  priced : cost ≤ limit

abbrev Search (R : Frame j) (t : Raised.Plan) (e : ℕ) (find : Monomial) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile →
      Choice A (find.eval (GI.Enumeration.workScale d) (vectorSize t j))

abbrev Terminal (R : Frame j) (t : Raised.Plan) (e : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (C : Split.Cyclic A.top.ker d u), A.LiftList C →
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → ∀ y : N.VectorPair, TerminalAnswer R t N y

def service (hd : 5 ≤ d) (price : Mixed.Budget t e)
    (grants : Reserve.Grants t find q j) (search : Search R t e find)
    (terminal : Terminal R t e) (branch : SplitCase R t e X) :
    VectorService R t e X :=
  fun N A hn hr path localMass z go hl hm y finish sound =>
    let c := search N A hn hr path
    let h := Restriction.decide hd grants A hn ⟨A.plainTest c.test,c.cost,c.priced⟩
    charged hd price go h.cost h.priced <|
      match c.test with
      | .inl a => (terminal N A a.1 a.2 hn hr path y).action z go finish sound
      | .inr b => branch N A hn hr path localMass z go hl hm y finish sound b.branch

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared

namespace GI.Faithful.Ordinary.Frame.Enumeration.RelativeRate

export GI.Faithful.Ordinary.Frame.Quartic.RelativeRate (tariff order)

end GI.Faithful.Ordinary.Frame.Enumeration.RelativeRate

namespace GI.Faithful.Ordinary.Frame.Enumeration.Model

open GI.Bound GI.Tables

def budgetRate (t : Raised.Plan) (w c : Monomial) (r : Rates) : Rules :=
  let b := RelativeRate.tariff t r
  {b with prices := {b.prices with
    work := (w.plus ⟨0,32768⟩).substitute (Reserve.size t).asWork
    calls := c.substitute (Reserve.size t)}}

variable {d : ℕ} (base : Raised.Plan) (k : ℕ) (find w c : Monomial) (r : Rates)

def budgeted : Raised.Plan :=
  let t := seed base k
  let q := budgetRate (Coverage.prepare t) w c r
  {base with other := (Reserve.fund t find q).other}

variable {β : ℕ} [GI.Enumeration.Cells β]

theorem enough : 126 ≤ (plan base k).a :=
  (by decide : 126 ≤ 17408).trans (le_max_left _ _)

theorem budgetGrants (j : Internal d) :
    let t := plan (budgeted base k find w c r) k
    Reserve.Grants t find (budgetRate t w c r) j :=
  let t := seed base k
  let q := budgetRate (Coverage.prepare t) w c r
  Reserve.supply t find q (compareRate t) (Top.rules t.rates) j

theorem budgetSize (j : Internal d) :
    vectorSize (plan (budgeted base k find w c r) k) j = vectorSize (plan base k) j := rfl

private theorem extra_index (b x y : ℕ) :
    max b (max (max x b) y) = max b (max x y) := by omega

theorem budgetIndex :
    (rules (budgeted base k find w c r) k).index = (rules base k).index :=
  let t := seed base k
  let s := Coverage.prepare t
  extra_index s.depth t.other.index
    (Coverage.localRate s (compareRate t) (Top.rules t.rates)).index

end GI.Faithful.Ordinary.Frame.Enumeration.Model
