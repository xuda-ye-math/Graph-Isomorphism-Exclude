module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAlpha

@[expose] public section

/-!
# The comparison group over a common quotient and both projection kernels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B X Q : Type} [Group B] [Group X] [Group Q] (π : B →* Q) (η : X →* Q)

def bridge : Subgroup (B × X) where
  carrier := {g | π g.1 = η g.2}
  one_mem' := by change π 1 = η 1; rw [map_one,map_one]
  mul_mem' := by
    intro x y hx hy
    change π (x.1*y.1) = η (x.2*y.2)
    rw [map_mul,map_mul,show π x.1 = _ from hx,show π y.1 = _ from hy]
  inv_mem' := by
    intro x hx
    change π x.1⁻¹ = η x.2⁻¹
    rw [map_inv,map_inv,show π x.1 = _ from hx]

def back := (MonoidHom.fst B X).comp (bridge π η).subtype
def forward := (MonoidHom.snd B X).comp (bridge π η).subtype

theorem bridge_agree (g : bridge π η) : π (back π η g) = η (forward π η g) := g.property

theorem back_onto (h : Surjective η) : Surjective (back π η) := by
  intro b
  obtain ⟨x,hx⟩ := h (π b)
  exact ⟨⟨(b,x),hx.symm⟩,rfl⟩

theorem forward_onto (h : Surjective π) : Surjective (forward π η) := by
  intro x
  obtain ⟨b,hb⟩ := h (η x)
  exact ⟨⟨(b,x),hb⟩,rfl⟩

def forward_kernel : (forward π η).ker ≃* π.ker where
  toFun g := ⟨back π η g.val,MonoidHom.mem_ker.mpr (by
    rw [bridge_agree,MonoidHom.mem_ker.mp g.property,map_one])⟩
  invFun b := ⟨⟨(b.val,1),by
    change π b.val = η 1
    rw [map_one,MonoidHom.mem_ker.mp b.property]⟩,rfl⟩
  left_inv g := Subtype.ext (Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.mp g.property).symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl

def back_kernel : (back π η).ker ≃* η.ker where
  toFun g := ⟨forward π η g.val,MonoidHom.mem_ker.mpr (by
    rw [← bridge_agree,MonoidHom.mem_ker.mp g.property,map_one])⟩
  invFun x := ⟨⟨(1,x.val),by
    change π 1 = η x.val
    rw [map_one,MonoidHom.mem_ker.mp x.property]⟩,rfl⟩
  left_inv g := Subtype.ext (Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp g.property).symm rfl))
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem forward_primary {p : ℕ} (h : IsPGroup p π.ker) :
    IsPGroup p (forward π η).ker := h.of_equiv (forward_kernel π η).symm

end Passive

end Mixed
end GI.LogSquared.Positions
end

