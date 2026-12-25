module

public import GIReduce.Table.Fixed.Service

@[expose] public section

/-!
# The fixed-series algorithm

The same continuation is used for the parent matrix and all recursive
tables produced by an abelian chief step. Its lower subgroup is strictly
larger in both cases. At the final level the action is trivial and one
conjunction of diagonal cells suffices.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)

abbrev Solver (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (B : Subgroup H) :=
  {n : ℕ} → (ρ : RightAction H (Fin n)) → B ≤ ρ.toPerm.ker → Cells H n → Cmd R r t (Answer H)

def diagonalCells (c : Cells H n) := (List.finRange n).map (fun i => c i i)

def terminal : Solver R r t (⊤ : Subgroup H) :=
  fun _ _ c => S.impose r t hd (diagonalCells c)

variable {r} (M : Merge r d) {B U : Subgroup H}

namespace Factor

variable [B.Normal] [U.Normal] (A : Factor s B U)
    (next : Solver R r t U) (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker)
    (c : Cells H n)

def visit (a : Fin (A.orbits ρ).count) (u : H) : Cmd R r t (Answer H) :=
  letI := A.decideAbelian S
  letI := A.membership S
  if h : IsMulCommutative (sectionGroup B U) then
    let L := A.lifts S
    (A.orbits ρ).abelian S r t hd L a c u (next L.action L.kernel)
  else
    (M.call S t A h ρ hb a u c).bind fun z => .done (shrink S.base z)

/-- Sift tests, parent enumeration and the transversal search are local
work. The per-request fees of the branch tables are charged separately. -/
def setup (N : ℕ) := N ^ 32

def stage : Cmd R r t (Answer H) :=
  let p := A.orbits ρ
  .charge (setup (t.measure R) * t.measure R ^ r.operation)
    ((p.advance S (A.visit S t hd M next ρ hb c)).bind (next p.action p.kernel))

end Factor

def Chain.run : {B : Subgroup H} → Chain H s B → Solver R r t B
  | _, .top => terminal S r t hd
  | _, @Chain.step _ _ _ _ _ _ _ A tail =>
    A.stage S t hd M (run tail)

end GI.Tables.Fixed
