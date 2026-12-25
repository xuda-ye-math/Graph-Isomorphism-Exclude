module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Power
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Over

@[expose] public section

/-!
# Coordinate systems over a working extension field

Restrict the coordinate maps to the original fourth tensor via the
injective extension map. All label transport is inherited from the
action over the working field.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Projection

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (D : Type) [Field D] [Algebra N.powerBase.K D] (hk : k ≤ N.dimension^132)
    (a : RightAction N.G (Fin k)) (W : Fin k → Type)
    [∀ i, AddCommGroup (W i)] [∀ i, Module D (W i)]
    (π : ∀ i, N.ExtendedFourth D →ₗ[D] W i)
    (hj : Function.Injective (fun v i => π i v))
    (ht : ∀ i (g : N.G) (v : N.ExtendedFourth D), v ∈ LinearMap.ker (π i) →
      (N.actionOver D).act g v ∈ LinearMap.ker (π (a.act i g)))

def over : Projection N where
  count := k
  small := hk
  labels := a
  W := W
  project i v := π i (FourthPower.extend N.powerBase.K D N.V v)
  joint := fun _ _ h => FourthPower.extend_injective N.powerBase.K D N.V (hj h)
  carry := by
    intro i g v w h
    let f := FourthPower.extend N.powerBase.K D N.V
    have he := ht i g (f v - f w) (by rw [LinearMap.mem_ker,map_sub,sub_eq_zero]; exact h)
    rw [LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero] at he
    rw [← N.actionOver_extend,← N.actionOver_extend]
    exact he

theorem read_over (i : Fin k) (v : N.V) :
    (over D hk a W π hj ht).chart.read i v = π i (N.powerOver D v) := by
  rw [N.powerOver_eq]
  rfl

end GI.Vector.Affine.Frame.Coordinate.Projection
