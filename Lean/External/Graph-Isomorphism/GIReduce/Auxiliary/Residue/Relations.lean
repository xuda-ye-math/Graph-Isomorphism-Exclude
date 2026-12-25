module

public import GIReduce.Auxiliary.Residue.Kernels
public import GITheory.Auxiliary.Residue.Limit

@[expose] public section

/-!
# Simultaneous relation testing for the whole group

The widths record actual kernel comparisons. Every entry after the
first uses the basis of the preceding image tensored with the original
domain basis. A failure immediately ends the process.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]

namespace Rule

variable (P : Rule F G D A B)

structure Level (j n : ℕ) where
  data : Slice F G A B
  accurate : P.Accurate data j
  coords : IndexedBasis F data.U
  small : coords.1 ≤ n

structure Trace (j n s t : ℕ) where
  outcome : Restriction P.coherent s ⊕ P.Level j n
  widths : List ℕ
  count : widths.length ≤ j+1
  limit : ∀ x ∈ widths, x ≤ max t (n*t)

variable [DecidableEq F] [Finite F] {s p k n m t : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F)

namespace Level

variable {P} {j : ℕ} (z : P.Level j n)

def domain (c : Basis (Fin t) F D) : Basis (Fin (z.coords.1*t)) F (z.data.U ⊗[F] D) :=
  (z.coords.2.tensorProduct c).reindex finProdFinEquiv

variable (a : Basis (Fin n) F A) (b : Basis (Fin m) F B) (c : Basis (Fin t) F D)

def next : Restriction P.coherent s ⊕ P.Level (j+1) n :=
  let Q := P.extend z.data
  let u := z.domain c
  match Q.test L d a b u with
  | .proper w => .inl (w.weaken (needed z.accurate))
  | .full h =>
    .inr ⟨_,step z.accurate h (Q.sectionOf a u),Q.basis a u,Q.basis_length a u⟩

end Level

variable (a : Basis (Fin n) F A) (b : Basis (Fin m) F B) (c : Basis (Fin t) F D)

def run : (j : ℕ) → P.Trace j n s t
  | 0 =>
    let result := match P.test L d a b c with
      | .proper w => Sum.inl (w.weaken necessary)
      | .full h => Sum.inr (show P.Level 0 n from
          ⟨_,P.first h (P.sectionOf a c),P.basis a c,P.basis_length a c⟩)
    ⟨result,[t],le_rfl,fun x hx => (List.mem_singleton.mp hx).le.trans (le_max_left _ _)⟩
  | j+1 =>
    let r := run j
    match r.outcome with
    | .inl w => ⟨.inl w,r.widths,r.count.trans (Nat.le_succ _),r.limit⟩
    | .inr z =>
      ⟨z.next L d a b c,z.coords.1*t :: r.widths,Nat.succ_le_succ r.count,by
        intro x hx
        rcases List.mem_cons.mp hx with he|he
        · exact he.le.trans ((Nat.mul_le_mul_right _ z.small).trans (le_max_right _ _))
        · exact r.limit _ he⟩

def relations := P.run L d a b c n

theorem comparisons : (P.relations L d a b c).widths.length ≤ n + 1 :=
  (P.relations L d a b c).count

theorem width (x : ℕ) (hx : x ∈ (P.relations L d a b c).widths) :
    x ≤ max t (n*t) := (P.relations L d a b c).limit _ hx

end Rule

end GI.Auxiliary.Residue
