module

public import GIMachine.Auxiliary.SingleExponential.Operators.Moving
public import GIReduce.Auxiliary.SingleExponential.Operators.Tails

@[expose] public section

/-!
# Exact requests on the retained letters

Every source-target pair uses the same list of stabilizer tails.
Move the chosen tail to the target and absorb the omitted subgroup
in the second correcting algebra. Both directions share the list
construction and the reply assembly.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest
open Recursion

def Queries.reverse {K C V H : Type} [Field K] [Group H] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {B : Coefficients K H C} {P : Anchor B V} [Finite C]
    {Q : Question P.flip} {u s n p : ℕ} {x y : Fin u → V} (W : Queries Q x y s n p) :
    Queries Q.reverse x y s n p where
  count := W.count
  bound := W.bound
  job := W.job
  size := W.size
  rank := W.rank
  env := W.env
  combine i j a := let r := W.combine i j a
    ⟨r.answer,r.exact.trans (Question.reverse_iff Q _ _).symm,r.short⟩

variable {q : Instance} {f : Recursion.Frame Forest.history q} {k : ℕ}
    (d : Forest.Display f (Fin k)) {H : Subgroup f.K} (l : List H)
    (top : listGroup l = ⊤) (r : Finset (Fin k))
    {u : ℕ} (hu : H.index ≤ u) (hd : 4 * (d.domain rᶜ).card ≤ 3*q.degree)

variable {K C V : Type} [Field K] [Finite K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    {B : Coefficients K H C} (P : Anchor B V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
    [Finite V] [Finite C] (pos : 0 < n)
    (x y : Fin u → V) (hx : ∀ i, P.read (x i) = 1)

abbrev tails := Centers.reps d H l top r u

abbrev trial (i j : Fin u) (a : Fin (tails d l top r (u := u)).length) :=
  child P b c pos (Centers.field_kernel d.parts H r B.σ)
    (Centers.gens d H l top r) (Centers.gens_top d H l top r)
    (Centers.field_kernel d.parts H rᶜ B.σ) (Centers.cross d.parts H disjoint_compl_left)
    (Centers.action d H rᶜ) (Centers.faithful d H rᶜ)
    (Centers.gens d H l top rᶜ) (Centers.gens_top d H l top rᶜ)
    (x i) (P.ρ.act ((tails d l top r).get a)⁻¹ (y j))

def queries : Queries (P.first (Centers.field_kernel d.parts H r B.σ)) x y q.degree n p where
  count := (tails d l top r (u := u)).length
  bound := (Centers.reps_spec d H l top r hu).1
  job := trial d l top r P b c pos x y
  size _ _ _ := by rw [trial,degree]; exact hd
  rank _ _ _ := by rw [trial,dimension]
  env _ _ _ := by rw [trial,environment]
  combine i j a := by
    let _ : Finite q.G := q.D.finite
    let v := tails d l top r (u := u)
    let Q := P.first (Centers.field_kernel d.parts H r B.σ)
    let z := fun e : Fin v.length => Centers.branch (J := Centers.side d.parts H rᶜ)
      (Centers.commutators d H l r) (v.get e) (a e).answer
    refine Centers.merge v (Centers.reps_spec d H l top r hu).2 z ?_
      (Centers.domain H).member (Centers.domain H).member_iff (Q.ternary _ _)
    intro e
    refine Centers.branch_exact _ (Centers.commutators_eq d H l top r) (v.get e)
      (a e).answer ?_
    intro t g
    erw [(a e).exact]
    exact P.reduce (ZMod p) (Centers.field_kernel d.parts H r B.σ)
      (Centers.field_kernel d.parts H rᶜ B.σ) (Centers.cross d.parts H disjoint_compl_left)
      (hx i) (y j) g t (v.get e)

def projected (rev : Bool) :
    Queries (P.projected (Centers.field_kernel d.parts H r B.σ) rev) x y q.degree n p := by
  cases rev
  · exact queries d l top r hu hd P b c pos x y hx
  let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
  exact Queries.reverse (queries d l top r hu hd P.flip b (c.map (opLinearEquiv (ZMod p)))
    pos x y (fun i => congrArg op (hx i)))

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving
