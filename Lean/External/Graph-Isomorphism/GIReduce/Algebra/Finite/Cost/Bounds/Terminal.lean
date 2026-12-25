module

public import GIReduce.Algebra.Finite.Cost.Bounds.Modes
public import GIReduce.Algebra.Finite.Cost.Bounds.Split

@[expose] public section

/-!
# Row arithmetic in the commuting base cases

Compute the operator algebra, carrying space and stabilizer exponent
only on branches using them. One linear solve gives the inverse of a
nonzero operator. In the affine case a second solve can be needed for
evaluation at the displacement vector. Preimage services and group
operations are outside this row accounting.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Module RowProgram
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    {h : ℕ} {c : Capacity P}

abbrev data (N : Frame.{u,v} p P) :=
  N.action.opCoordinates N.gens N.coords N.generated

def algebraLimit (b g : ℕ) := algebraUnits (b^2) g

def algebraFee (e : Fits c N h) : Fee (algebraLimit c.b c.g) :=
  ⟨units (algebra N.action N.gens N.coords),by
    apply (algebra_units _ _ _).trans
    have h₁ : N.coords.gens.length * N.coords.tests.length ≤ c.b^2 := e.pairCount
    have h₂ := e.count
    unfold algebraLimit algebraUnits roundUnits
    gcongr⟩

theorem data_bounds (e : Fits c N h) :
    (data N).gens.length ≤ c.b^2+1 ∧ (data N).tests.length ≤ c.b^2 := by
  have hl := N.action.opCoordinates_length N.gens N.coords N.generated
  exact ⟨hl.1.trans (Nat.succ_le_succ e.pairCount),hl.2.le.trans e.pairCount⟩

def solveLimit (b : ℕ) := solveUnits (b^2+1) (b^2+b)

def inverseFee (e : Fits c N h) (z : N.action.operators) : Fee (solveLimit c.b) :=
  ⟨units (solve (data N) (data N) (LinearMap.mulLeft _ z) 1),by
    apply (solve_units _ _ _ _).trans
    obtain ⟨hg,ht⟩ := data_bounds e
    have h₁ := ht.trans (Nat.le_add_right _ c.b)
    unfold solveLimit solveUnits
    gcongr⟩

def evaluationFee (e : Fits c N h) (v w : N.V) : Fee (solveLimit c.b) :=
  ⟨units (solve (data N) N.coords (N.action.evaluate v) w),by
    apply (solve_units _ _ _ _).trans
    have hg := (data_bounds e).1
    have ht := ((le_max_right _ _).trans e.width).trans (Nat.le_add_left _ (c.b^2))
    unfold solveLimit solveUnits
    gcongr⟩

def carryingLimit (b : ℕ) := carryingUnits (b^2+1) b b b

def carryingFee (e : Fits c N h) (rs ts : List N.V)
    (hr : rs.length ≤ c.b) (ht : ts.length ≤ c.b) : Fee (carryingLimit c.b) :=
  ⟨((carries N.action N.coords (data N) rs ts).requests pair).length,by
    apply (carries_spec _ _ _ _ _).2.trans
    have hg := (data_bounds e).1
    have hz := (le_max_right _ _).trans e.width
    unfold carryingLimit carryingUnits observationUnits
    gcongr⟩

def rankFee (e : Fits c N h) (rs : List N.V) (hr : rs.length ≤ c.b) : Fee (rankLimit c.b) :=
  ⟨units (extract rs N.coords.tests),by
    apply (extract_units _ _).trans
    have hz := (le_max_right _ _).trans e.width
    unfold rankLimit
    gcongr⟩

def indexLimit (b : ℕ) := carryingLimit b + (7*(b^2+1)+3)*b^2

def indexFee (e : Fits c N h) (rs : List N.V) (hr : rs.length ≤ c.b) : Fee (indexLimit c.b) :=
  plus (carryingFee e rs rs hr hr)
    ⟨units (extract (N.action.carryRows N.coords (data N) rs rs) (data N).tests),by
      apply (extract_units _ _).trans
      rw [LinearRight.carryRows_length]
      obtain ⟨hg,ht⟩ := data_bounds e
      gcongr⟩

def subspaceLimit (b g : ℕ) :=
  algebraLimit b g + ((rankLimit b + rankLimit b) +
    (carryingLimit b + (solveLimit b + indexLimit b)))

def subspaceFee (e : Fits c N h) (x : Rows N) (a : SmallRows c x) (hs : N.action.Scalar) :
    Fee (subspaceLimit c.b c.g) :=
  let _ := (data N).decEq
  plus (algebraFee e) <|
    plus (plus (rankFee e x.rs a.source) (rankFee e x.ts a.target)) <|
      if (echelon x.rs N.coords.tests).length = (echelon x.ts N.coords.tests).length then
        plus (carryingFee e x.rs x.ts a.source a.target) <|
          match N.action.pickUnit (data N) (N.action.carryRows N.coords (data N) x.rs x.ts) with
          | none => free _
          | some z => plus (inverseFee e z.val) (indexFee e x.rs a.source)
      else free _

end GI.FiniteAlgebra.Dispatch.Cost
