module

public import GIReduce.Auxiliary.SingleExponential.Operators.Bases
public import GIMachine.Auxiliary.SingleExponential.Double.Job

@[expose] public section

/-!
# Genuine two-unit requests on the retained letters

The two based algebras are concrete row subalgebras, each of
dimension at most the square of the original dimension. Neither
the ambient prime dimension nor the prime-field charge increases.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)

omit [Algebra (ZMod p) K] [IsScalarTower (ZMod p) K V]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C] in
include b in
theorem positive {P : Anchor B V} (Q : Question P) {x y : V} (h : Q.solutions x y ≠ Set.univ) :
    0 < n := by
  cases subsingleton_or_nontrivial V with
  | inl t => exact False.elim (h (Set.eq_univ_of_forall fun g => ⟨1,Q.retain (t.elim _ _)⟩))
  | inr t =>
    let _ := Module.Finite.of_basis b
    rw [← Fintype.card_fin n,← finrank_eq_card_basis b]
    exact finrank_pos

variable [Finite V] (pos : 0 < n)
    {H J : Subgroup G} [DecidableEq J]
    (h : H ≤ B.σ.ker) (l : List H) (top : listGroup l = ⊤)
    (j : J ≤ B.σ.ker) (comm : ∀ a ∈ J, ∀ b ∈ H, a*b = b*a)
    {d : ℕ} (π : J →* Equiv.Perm (Fin d)) (inj : Function.Injective π)
    (a : List J) (gen : listGroup a = ⊤) (x y : V)

def child : Double.Job where
  p := p
  F := ZMod p
  k := 1
  e := Basis.singleton (Fin 1) (ZMod p)
  G := J
  X := Fin d
  V := V
  A := (actionOver (ZMod p) P.post).range
  B := algebraOver (ZMod p) (P.omitted h)
  q := {
    letters := ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
    action := π
    faithful := inj
    gens := a
    top := gen
    P := P.request (ZMod p) h j comm
    m := (P.rightBasis b c).1
    n := n
    l := (P.leftBasis b c h l top).1
    a := (P.rightBasis b c).2
    b := b
    c := (P.leftBasis b c h l top).2
    source := x
    target := y }
  positive := pos

local notation "q" => child P b c pos h l top j comm π inj a gen x y

theorem degree : (q).degree = d := Fintype.card_fin d

theorem dimension : (q).dimension = n := (q).dimension_eq.trans (Nat.mul_one n)

theorem environment : (q).env = p := by
  apply Double.Job.effective
  · rw [dimension,pow_two,show (q).k = 1 from rfl,Nat.mul_one]
    exact Rectangle.range_size (actionOver (ZMod p) P.post) c b
  rw [dimension,pow_two,show (q).k = 1 from rfl,Nat.mul_one]
  exact P.omitted_size h (c.map (opLinearEquiv (ZMod p))) b l top

theorem correct [Finite C] [H.Normal] (hx : P.read x = 1) (g : J) :
    g ∈ (q).q.solutions ↔ g.val ∈ (P.first h).solutions x y :=
  P.request_iff (ZMod p) h j comm g hx y

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
