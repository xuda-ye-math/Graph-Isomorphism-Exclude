module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSurvivors

@[expose] public section

/-!
# Recover each coordinate by inner conjugation using only its own table
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.RadicalFree Function GI.FiniteAlgebra Subgroup
variable {Q : Type} [Group Q] [DecidableEq Q]
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (tables : ∀ i, CoverTable (simpleType P i))

def agreeAt (g : Q) (i : Index P) (a : simpleType P i) : Bool :=
  (tables i).rows.all fun x => decide
    (g * component P i x * g⁻¹ = component P i (a*x*a⁻¹))

def locateAxis (g : Q) (i : Index P) : simpleType P i :=
  ((tables i).rows.find? (agreeAt P tables g i)).getD 1

omit [DecidableEq Q] in
theorem inner_axis (v : ∀ i, simpleType P i) (i : Index P) (x : simpleType P i) :
    (Upper.system P).product v * component P i x * ((Upper.system P).product v)⁻¹ =
      component P i (v i*x*(v i)⁻¹) := by
  classical
  have h : v * Pi.mulSingle i x * v⁻¹ = Pi.mulSingle i (v i*x*(v i)⁻¹) := by
    funext j
    by_cases he : j = i
    · subst j; simp
    simp [Pi.mulSingle_eq_of_ne he]
  have he := congrArg (Upper.system P).product h
  rw [map_mul,map_mul,map_inv,Movement.Blocks.single,Movement.Blocks.single] at he
  exact he

theorem agree_iff (v : ∀ i, simpleType P i) (i : Index P) (a : simpleType P i) :
    agreeAt P tables ((Upper.system P).product v) i a ↔ a = v i := by
  rw [agreeAt,List.all_eq_true]
  constructor
  · intro h
    have hz : a⁻¹ * v i ∈ center (simpleType P i) := by
      apply mem_center_iff.mpr
      intro x
      have hx := of_decide_eq_true (h x ((tables i).all x))
      rw [inner_axis] at hx
      have hc := component_injective P i hx
      calc
        _ = a⁻¹ * (a*x*a⁻¹) * v i := by group
        _ = a⁻¹ * (v i*x*(v i)⁻¹) * v i := by rw [hc]
        _ = _ := by group
    rw [Simple.center_bot,mem_bot,inv_mul_eq_one] at hz
    exact hz
  · rintro rfl x _
    exact decide_eq_true (inner_axis P v i x)

theorem locate_product (v : ∀ i, simpleType P i) :
    locateAxis P tables ((Upper.system P).product v) = v := by
  funext i
  unfold locateAxis
  cases he : (tables i).rows.find? (agreeAt P tables ((Upper.system P).product v) i) with
  | none =>
    exact (List.find?_eq_none.mp he (v i) ((tables i).all _)
      ((agree_iff P tables v i _).mpr rfl)).elim
  | some a => exact (agree_iff P tables v i a).mp (List.find?_some he)

end Passive

end Mixed
end GI.LogSquared.Positions
end

