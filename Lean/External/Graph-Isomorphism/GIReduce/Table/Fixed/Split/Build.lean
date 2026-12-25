module

public import GIReduce.Table.Fixed.Split.Node

@[expose] public section

/-!
# Constructing the needed series from individual normal splits

To find a minimal normal subgroup, follow only the lower subinterval.
Only in the affine case do we build the upper chain. Its construction
recursively refines strict intervals and appends them to a common tail.
-/

namespace GI.Tables.Fixed.Splitter

open GI.Bound

variable {d k : ℕ} (D : Splitter d k) (x : ImageTask d k)

def first (U : Node x) (h : (Node.bot x).group < U.group) : First x × ℕ :=
  let (v, cost) := D.ask x (Node.bot x) U h
  match v with
  | .chief he => (U.first he, cost)
  | .split M hl _hu =>
    let (a, z) := first M hl
    (a, cost + z)
termination_by U.rank
decreasing_by exact M.rank_mono U _hu

def finder : Finder d k where
  choose x := D.first x (Node.top x) (Node.proper x)

def series (B U : Node x) (h : B.group < U.group)
    (tail : Chain x.P x.b U.group) : Chain x.P x.b B.group × ℕ :=
  let (v, cost) := D.ask x B U h
  match v with
  | .chief he => (.step (B.factor U he) tail, cost)
  | .split M hl hu =>
    let (upper, z) := series M U hu tail
    let (low, w) := series B M hl upper
    (low, cost + z + w)
termination_by U.rank - B.rank
decreasing_by
  all_goals
    have := B.rank_mono M hl
    have := M.rank_mono U hu
    omega

def above (F : First x) : Chain x.P x.b F.U × ℕ :=
  let B := Node.ofFirst F
  let U := Node.top x
  letI := B.ltTest U
  if h : B.group < U.group then D.series x B U h .top
  else
    have he : F.U = ⊤ := eq_of_le_of_not_lt le_top h
    (he.symm ▸ Chain.top, 0)

def affine (r : Rates) : Affine d k where
  upper x F _ :=
    let (D, z) := D.above x F
    (D, x.b ^ 2 * x.N ^ r.operation + z)

end GI.Tables.Fixed.Splitter
