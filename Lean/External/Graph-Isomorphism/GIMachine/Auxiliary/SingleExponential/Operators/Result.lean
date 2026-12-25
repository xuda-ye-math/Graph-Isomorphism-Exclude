module

public import GIMachine.Auxiliary.SingleExponential.Operators.Child
public import GIReduce.Auxiliary.SingleExponential.Operators.Restore

@[expose] public section

/-!
# Outcomes of the identity-coordinate reduction

A cut uses exactly one smaller two-unit request with a known non-full
label set. A proper relaxation returns the complete native leaf data.
The stationary case is decided directly by one identity transfer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    (P : Anchor (Coefficients.constant (K := K) (G := G) (C := C)) V)

structure Smaller (S : Set G) (s n p : ℕ) where
  job : Double.Job
  size : 3 * job.degree ≤ 2 * s
  rank : job.dimension = n
  env : job.env = p
  strict : job.q.solutions ≠ Set.univ
  convert : job.q.Reply → Components.Nonfull S

inductive Result (x y : V) (s n p : ℕ) where
  | reject (empty : P.exactTest.solutions x y = ∅)
  | all (source : ∀ g t, P.move g t x = x) (target : ∀ g t, P.move g t x = y)
  | proper (Q : Question P)
      (lifts : Relaxation (Chart.single G) Q (fun _ => x) (fun _ => y))
  | cut (r : Smaller (P.exactTest.solutions x y) s n p)

variable {P} {x y : V}

def supply (Q : Question P) (full : Q.solutions x y = Set.univ) (proper : Q.D x ≠ ⊤)
    (u : ∀ g, Q.Reply x x g) (v : Q.Reply x y 1) :
    Relaxation (Chart.single G) Q (fun _ => x) (fun _ => y) where
  proper _ := proper
  U _ g := (u g).get (Q.source full g)
  V _ := v.get (full.symm ▸ Set.mem_univ _)
  source _ g := (u g).pass _
  target _ := v.pass _

theorem stationary_full (fixed : ∀ g, P.ρ.act g x = x) (h : 1 ∈ P.exactTest.solutions x y) :
    P.exactTest.solutions x y = Set.univ :=
  Set.eq_univ_of_forall fun g => by simpa using P.exactTest.compose (P.fixed_exact fixed g) h

theorem stationary_empty (fixed : ∀ g, P.ρ.act g x = x) (h : 1 ∉ P.exactTest.solutions x y) :
    P.exactTest.solutions x y = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  exact fun g hg => h (by simpa using P.exactTest.compose (P.fixed_exact fixed g⁻¹) hg)

variable (P)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)
variable [Finite C] [Finite V] (x y : V) (hx : P.read x = 1) (hy : P.read y = 1)

open Classical in
def stationary (s : ℕ) (fixed : ∀ g, P.ρ.act g x = x) : Result P x y s n p :=
  if h : 1 ∈ P.exactTest.solutions x y then
    let full := stationary_full fixed h
    if he : P.centralizer x = ⊤ then
      let r := P.exactTest.unrestricted full he
      .all r (P.exact_free r h).2
    else
      .proper P.exactTest (supply _ full he
        (P.direct b c x x hx hx) (P.direct b c x y hx hy 1))
  else .reject (stationary_empty fixed h)

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
