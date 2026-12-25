module

public import GIMachine.Auxiliary.SingleExponential.Operators.Families
public import GIMachine.Auxiliary.SingleExponential.Operators.Collect
public import GIReduce.Auxiliary.SingleExponential.Operators.Orbits
public import GIReduce.Auxiliary.SingleExponential.Forest.Output

@[expose] public section

/-!
# Choosing a moving-center relaxation

Use the first probe that either fails fullness or has a proper kernel.
Otherwise solve on the bounded source orbits, with no recursive calls.
A nonscalar source is needed only in this last case.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest
open Recursion

variable {q : Instance} {f : Recursion.Frame Forest.history q} {u : ℕ}
    {ρ : RightAction f.K (Fin u)} {H : Subgroup f.K} (A : Chart ρ H)
    (l : List H) (top : listGroup l = ⊤)
    {K C V : Type} [Field K] [Finite K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    {B : Coefficients K H C} (P : Anchor B V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
    [Finite V] [Finite C]
    (x y : Fin u → V) (hx : ∀ i, P.read (x i) = 1) (hy : ∀ i, P.read (y i) = 1)
    (proper : ∃ i, P.centralizer (x i) ≠ ⊤)

def limit (s u : ℕ) := (2 ^ (4*s) * u)^3

variable (bound : ∀ i, (P.ρ.action.stabilizer (x i)).index ≤ limit q.degree u)

def directQueries (n p : ℕ) : Queries P.exactTest x y q.degree n p where
  count := 0
  bound := Nat.zero_le _
  job _ _ := Fin.elim0
  size _ _ r := Fin.elim0 r
  rank _ _ r := Fin.elim0 r
  env _ _ r := Fin.elim0 r
  combine i j _ :=
    let _ : Finite q.G := q.D.finite
    Centers.directCell P l top (x i) (y j) _ (bound i)
      (Centers.domain H).member (Centers.domain H).member_iff

open Classical in
def direct : Outcome A P x y q.degree n p :=
  if all : A.joint P.exactTest x y = Set.univ then
    let e : ∀ i, P.exactTest.D (x i) ≠ ⊤ := by
      obtain ⟨j,hj⟩ := proper
      exact A.proper _ x y all (i := j) hj
    .proper _ (A.relax P.exactTest x y all e
      (fun i g => P.direct b c (x i) (x (ρ.act i g)) (hx i) (hx _) (A.label i g))
      (fun i => P.direct b c (x i) (y i) (hx i) (hy i) 1))
  else .cut _ all (directQueries l top P x y bound n p)

variable (d : Forest.Display f (Fin 3)) (lower : ∀ i, q.degree ≤ 4 * d.parts.n i)
    (hu : H.index ≤ u) (o : Fin u)

open Classical in
def selected (rev : Bool) (i : Fin 3)
    (hi : Centers.seek d.parts P A o x y rev = some i) :
    Outcome A P x y q.degree n p :=
  let Q := Centers.probe d.parts P rev i
  if all : A.joint Q x y = Set.univ then
    let e := A.proper Q x y all (i := o)
      (fun t => Centers.found d.parts P A o x y hi ⟨all,t⟩)
    let test (j : Fin u) (v : V) (g : H) := P.projectedReply b c
      (Centers.field_kernel d.parts H {i} B.σ) (Centers.gens d H l top {i})
      (Centers.gens_top d H l top {i}) (x j) v (hx j) g rev
    .proper Q (A.relax Q x y all e (fun j g => test j (x (ρ.act j g)) (A.label j g))
      (fun j => test j (y j) 1))
  else
    .cut Q all (projected d l top {i} hu (Centers.size d i (lower i)) P b c
      (positive A Q x y b all) x y hx rev)

omit [Finite V] in
theorem orbit_bound (a : Centers.seek d.parts P A o x y false = none)
    (b : Centers.seek d.parts P A o x y true = none) (hu : H.index ≤ u) (i : Fin u) :
    (P.ρ.action.stabilizer (x i)).index ≤ limit q.degree u := by
  let _ : Finite q.G := q.D.finite
  exact (Centers.direct_index d.parts P A o x y a b (q.π.comp f.K.subtype)
    (q.D.inj.comp f.K.subtype_injective) i).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hu) 3)

def product : Outcome A P x y q.degree n p :=
  match a : Centers.seek d.parts P A o x y false with
  | some i => selected A l top P b c x y hx d lower hu o false i a
  | none =>
    match z : Centers.seek d.parts P A o x y true with
    | some i => selected A l top P b c x y hx d lower hu o true i z
    | none => direct A l top P b c x y hx hy proper (orbit_bound A P x y d o a z hu)

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving
