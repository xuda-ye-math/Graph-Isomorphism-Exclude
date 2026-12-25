module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Model
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Selection
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Paired

@[expose] public section

/-!
# One uniform choice of prices for all auxiliary algorithms

The optional additional reserve is installed before forming the
final packet prices. It cannot change the depth of a return path,
the bound on the vector domain or the exponent supplied to the
projection algorithm at a root with trivial top.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Model

open GI.Bound GI.Tables GI.Faithful.Linked

variable {d : ℕ} (base : Raised.Plan) (k : ℕ) (find : Monomial) (r : Rates)

def funded : Raised.Plan :=
  let t := seed base k
  let q := RelativeRate.tariff (Coverage.prepare t) r
  {base with other := (Reserve.fund t find q).other}

theorem grants (j : Internal d) :
    let t := plan (funded base k find r) k
    Reserve.Grants t find (RelativeRate.tariff t r) j :=
  let t := seed base k
  let q := RelativeRate.tariff (Coverage.prepare t) r
  Reserve.supply t find q (compareRate t) (Top.rules t.rates) j

theorem enough : 126 ≤ (plan base k).a :=
  (by decide : 126 ≤ 17408).trans (le_max_left _ _)

theorem panel (j : Internal d) :
    let t := plan base k
    Raised.Late.Fits j (Paired.tariff t.a (OrbitSolver.domain t) t.depth t.rates) t.other :=
  paired ((bounds base k).late j)

theorem funded_size (j : Internal d) :
    vectorSize (plan (funded base k find r) k) j = vectorSize (plan base k) j := rfl

private theorem same_index (b x y : ℕ) :
    max b (max (max x b) y) = max b (max x y) := by omega

theorem funded_index :
    (rules (funded base k find r) k).index = (rules base k).index :=
  let t := seed base k
  let s := Coverage.prepare t
  same_index s.depth t.other.index
    (Coverage.localRate s (compareRate t) (Top.rules t.rates)).index

end GI.Faithful.Ordinary.Frame.Quartic.Model
