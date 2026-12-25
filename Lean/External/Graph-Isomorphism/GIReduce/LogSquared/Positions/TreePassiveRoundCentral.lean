module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPair

@[expose] public section

/-!
# Central kernels on both projections and on the simple quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

theorem Paired.central_simple : D.simple.ker ≤ center D.position := by
  intro x hx
  have ha := D.central (show D.first x ∈ D.q.ker from hx)
  have hb : D.second x ∈ center D.model.cover.G := by
    rw [← D.model.cover.central,MonoidHom.mem_ker,← D.agree]
    exact hx
  apply mem_center_iff.mpr
  intro y
  exact Subtype.ext (Prod.ext (mem_center_iff.mp ha (D.first y))
    (mem_center_iff.mp hb (D.second y)))

theorem Paired.central_first : D.first.ker ≤ center D.position := by
  refine le_trans ?_ D.central_simple
  intro x hx
  rw [MonoidHom.mem_ker,simple,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]

theorem Paired.central_second : D.second.ker ≤ center D.position := by
  refine le_trans ?_ D.central_simple
  intro x hx
  rw [MonoidHom.mem_ker,D.agree,MonoidHom.mem_ker.mp hx,map_one]

def Paired.kernelEquiv : D.second.ker ≃ D.q.ker where
  toFun x := ⟨D.first x.val,by
    change D.simple x.val = 1
    rw [D.agree,MonoidHom.mem_ker.mp x.property,map_one]⟩
  invFun y := ⟨⟨(y.val,1),by
    change D.q y.val = D.model.cover.project 1
    rw [map_one,MonoidHom.mem_ker.mp y.property]⟩,rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.mp x.property).symm))
  right_inv _ := rfl

theorem Paired.card :
    Nat.card D.position = Nat.card D.q.ker * Nat.card D.model.cover.G := by
  rw [← D.second.ker.card_mul_index,index_ker,MonoidHom.range_eq_top.mpr D.second_onto,
    Nat.card_congr (topEquiv.toEquiv),Nat.card_congr D.kernelEquiv]

end Passive

end Mixed
end GI.LogSquared.Positions
end

