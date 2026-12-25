module

public import GIReduce.LogSquared.Coordinates.Moving

@[expose] public section

/-!
# Refining the joined scheme of moving simple and fixed abelian factors
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

open Join
variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {Y : X ⊕ J → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module F (Y i)]
    {M : TensorMotion F (fun i => Y (.inl i)) G}
    {σ : ∀ j, Normalized F G (Y (.inr j))}
    {T : SimpleSlots M} (P : Moving T) (L : ∀ j, LineBasis (projectiveFour (σ j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (Y i)] {ρ : LinearRight F G U} (R : Realization Y M σ ρ)

namespace Moving
def tables : ∀ k, Option (LineTable F (Fourth F (Y k)))
  | .inl x => P.rows x
  | .inr _ => none

def slots : SlotData (decomposition Y M σ ρ R) where
  rows := P.tables
  arrows g k := by
    change X ⊕ J at k
    cases k with
    | inl x => exact P.arrows g x
    | inr j => exact Aligned.keep

variable [DecidableEq F] (hd : 0 < finrank F U)

abbrev joined := (P.slots R).result (Join.scheme T L R) hd

theorem joined_bounds [Module.Finite F U] :
    let A := P.joined L R hd
    Fintype.card A.I ≤ (finrank F U) ^ (132+widthPower) ∧
    (∑ i, finrank F (A.W i)) ≤ (finrank F U) ^ (132+widthPower+4) ∧
    Fintype.card (A.I × A.I) ≤ (finrank F U) ^ ((132+widthPower)*2) :=
  (P.slots R).estimate (Join.scheme T L R) hd (Join.small T L R)

end Moving
end

end GI.LogSquared.Coordinates

