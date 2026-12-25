module

public import GIReduce.LogSquared.Positions.LightExecute

@[expose] public section

/-!
# Charging each pure span request at a single exponential in its own letter count
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι] {r : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    {S : Type} [Group S] (η : S →* D.lifted.ambient) (B : Short A w u r)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (x y : V) (E : Choices D R x)
    (z : D.lifted.ambient) (J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤)
    (i : Ticket D R x B) (hi : i ∈ queries D R x B l hl)
    [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F V)
open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms

variable [Finite S] (gs : List S) (hg : listGroup gs = ⊤)

variable [Finite F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (field : Basis (Fin e) (ZMod c) F)

open GI.Position.Batches.Mixed.Vector GI.Primitive GI.Position.BudgetTest
variable (aux : GI.Auxiliary.Solver.{0,0} F)

def lightPrice {t : ℕ} {W : Plan ι t} (z : State.{0} G X F W) (a b : ℕ) : z.Detailed → ℕ
  | ⟨⟨.inl ⟨i,_,.inl _⟩,_⟩,_⟩ => a * 2^(b*Fintype.card (z.p.atRow i))
  | _ => 0

omit [DecidableEq G] [Finite F] [Fintype ι] in
theorem lightPrice_le {t : ℕ} {W : Plan ι t} (z : State.{0} G X F W) (a b : ℕ)
    (q : z.Detailed) : lightPrice z a b q ≤ a * 2^(b*(GI.Selection.letterFactor*W.s.d)) := by
  rcases q with ⟨⟨⟨i,j,g|q|q|q⟩|q,h⟩,a⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (z.letters i)))
  all_goals exact Nat.zero_le _

theorem all_spans (A₀ b₀ : ℕ) :
    let root := weightedRoot D h s η B R x y E z J q a hc l hl i b gs hg hi
    let ops := Operations.ofFieldBasis.{0} D.lifted.Point field
    root.charge field aux ops (fun j => lightPrice j A₀ b₀) ≤
      2^(State.totalFactor*(2*(LinearLayout.mass A w+u)+u)) * (A₀ * 2^(b₀*(GI.Selection.letterFactor*u))) := by
  let root := weightedRoot D h s η B R x y E z J q a hc l hl i b gs hg hi
  let ops := Operations.ofFieldBasis.{0} D.lifted.Point field
  have hk : omegaWeight (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi) + u ≤ 2*(LinearLayout.mass A w + u)+u :=
    Nat.add_le_add_right (weight_le D h s η B R x y E z J q a hc l hl i hi b gs hg) _
  refine (root.charge_le field aux ops (fun j => lightPrice j A₀ b₀)
    (fun j => lightPrice_le j A₀ b₀) rfl).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk))

end Chart

end Mixed
end GI.LogSquared.Positions
end

