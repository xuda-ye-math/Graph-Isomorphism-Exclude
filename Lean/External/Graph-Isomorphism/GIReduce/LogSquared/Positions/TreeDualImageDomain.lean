module

public import GIReduce.LogSquared.Positions.TreeDualImageTransition
public import GIReduce.LogSquared.Positions.TreePassiveRoundNewLabels

@[expose] public section

/-!
# Use separate regular domains for old passive factors and the new active list
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open GI.Service Function
variable {O I Z P : Type} [Group P] {p r : ℕ}
    {B : O → PassiveFactor p r} (data : PassiveData P Z B)
    (T : I → Type) [∀ i, Group (T i)] [Fintype I] [∀ i, Fintype (T i)]
    [Fintype Z] [Fintype O] [∀ o, Fintype (B o).G]

def passiveDomain : Domain P (Points (fun o => (B o).G) Z) := by
  let u : P →* Full (fun o => (B o).G) Z := (MonoidHom.pi data.factor).prod data.base
  have hu : Injective u := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    obtain ⟨hf,hb⟩ := Prod.ext_iff.mp (MonoidHom.mem_ker.mp hx)
    exact mem_bot.mpr (data.joint x hb (congrFun hf))
  exact Cut.faithfulDomain u hu (Passive.domain _ _)

def pairDomain : Domain (P × (∀ i, T i)) (Points T (Points (fun o => (B o).G) Z)) :=
  Cut.faithfulDomain (MulEquiv.prodComm : (P × (∀ i, T i)) ≃* ((∀ i, T i) × P)).toMonoidHom
    (MulEquiv.prodComm : (P × (∀ i, T i)) ≃* ((∀ i, T i) × P)).injective (newDomain (passiveDomain data) T)

omit [∀ i, Group (T i)] in
theorem pair_degree :
    Fintype.card (Points T (Points (fun o => (B o).G) Z)) =
      (∑ i, Nat.card (T i)) + ((∑ o, Nat.card (B o).G) + Nat.card Z) := by
  simp only [points_count,Nat.card_eq_fintype_card]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

