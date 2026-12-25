module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Probe
public import GIMachine.Auxiliary.SingleExponential.Operators.Run

@[expose] public section

/-!
# Every question selected by the moving-center procedure is covariant
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite Recursion


section

variable {G : Type} [Group G] {N : Subgroup G}
    {K C V : Type} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {B : Coefficients K N C} {P : Anchor B V}
    {u n s p : ℕ} {ρ : RightAction G (Fin u)} {A : Chart ρ N}
    {x y : Fin u → V}

def Outcome.question : Outcome A P x y s n p → Question P
  | .proper Q _ => Q
  | .cut Q _ _ => Q

end

variable {q : Instance} {f : Recursion.Frame Forest.history q} {u : ℕ}
    {ρ : RightAction f.K (Fin u)} (o : Fin u)
    (t : Fin u → f.K) (ht : ∀ i, ρ.act o (t i) = i)
    (l : List (ρ.stabilizer o)) (top : listGroup l = ⊤)
    {K C V : Type} [Field K] [Finite K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    {B : Coefficients K (ρ.stabilizer o) C} (P : Anchor B V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
    [Finite V] [Finite C]
    (x y : Fin u → V) (hx : ∀ i, P.read (x i) = 1) (hy : ∀ i, P.read (y i) = 1)
    (proper : ∃ i, P.centralizer (x i) ≠ ⊤)

theorem run_natural (a : Forest.Displayed f) :
    Natural (run o t ht l top P b c x y hx hy proper a).question := by
  have precise (bound : ∀ i, (P.ρ.action.stabilizer (x i)).index ≤ limit q.degree u) :
      Natural (direct (Chart.centered o t ht) l top P b c x y hx hy proper bound).question := by
    unfold direct
    split <;> exact precise_natural P
  cases a with
  | trivial h => exact precise _
  | product _ _ _ _ d lo _ =>
    have bySide (rev i) (h : Centers.seek d.parts P (Chart.centered o t ht) o x y rev = some i) :
        Natural (selected (Chart.centered o t ht) l top P b c x y hx d lo
          (Centers.index ρ o) o rev i h).question := by
      unfold selected
      dsimp only
      split <;> exact probe_natural d.parts P rev i
    rw [run]
    unfold product
    split
    · exact bySide _ _ _
    split
    · exact bySide _ _ _
    exact precise _

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving
