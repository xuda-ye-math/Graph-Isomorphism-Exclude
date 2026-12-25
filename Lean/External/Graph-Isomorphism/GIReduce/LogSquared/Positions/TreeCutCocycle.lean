module

public import GIReduce.LogSquared.Positions.TreeCutPrimary
public import GIReduce.Algebra.Finite.Transport.Cut

@[expose] public section

/-!
# Affine transport projected along an invariant subspace
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (E : Equation F G V) {B : Submodule F V} (hb : E.linear.Stable B)
open GI.LogSquared.Classical.Natural

def genuine (ρ : LinearRight F G V) : Blocks.Sections.Cover F F G V :=
  coverOf {
    act := fun g => LinearEquiv.ofLinearMap (ρ.act g) (ρ.act g⁻¹)
      (LinearMap.ext fun x => ρ.vectors.inv_act x g)
      (LinearMap.ext fun x => ρ.vectors.act_inv x g)
    act_mul := fun g h => ⟨1,fun v => by simpa using ρ.act_mul g h v⟩ }

def action := E.linear.affine E.delta E.law

theorem at_zero (g : G) : (action E).act 0 g = E.delta g := by
  change E.linear.act g 0 + E.delta g = E.delta g
  rw [map_zero,zero_add]

theorem orbit : fibre E = {g | (action E).act 0 g = E.target} := by
  ext g
  simp only [fibre,Set.mem_ofPred_eq,at_zero]

def projected : Equation F G (V ⧸ B) where
  linear := E.linear.quotient B hb
  delta g := B.mkQ (E.delta g)
  law g h := by
    dsimp only
    rw [E.law,map_add]
    rfl
  target := B.mkQ E.target

theorem natural (v : V) (g : G) :
    (action (projected E hb)).act (B.mkQ v) g = B.mkQ ((action E).act v g) :=
  (map_add B.mkQ _ _).symm

theorem projects : fibre E ⊆ fibre (projected E hb) :=
  fun _ h => congrArg B.mkQ h

variable (c : GeneratorCoset G) (hc : c.solutions = fibre (projected E hb))

include hc in
theorem carries : B.mkQ (E.delta c.rep) = B.mkQ E.target := by
  change c.rep ∈ fibre (projected E hb)
  rw [← hc]
  exact mem_rightSet_self _ _

include hc in
theorem pulled : (action E).act E.target c.rep⁻¹ ∈ B := by
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change B.mkQ _ = 0
  rw [← natural E hb,← carries E hb c hc,← at_zero E,← natural E hb,map_zero,
    RightAction.act_inv]

end Cut

end Mixed
end GI.LogSquared.Positions
end

