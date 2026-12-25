module

public import GIReduce.LogSquared.Positions.TreeDualSylow

@[expose] public section

/-!
# The old coordinate factors through a primary kernel and a charged central kernel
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

open Function
variable {X Y G : Type} [Group X] [Group Y] [Group G] {p : ℕ} [Fact p.Prime]
    [Finite X] (f : X →* G) (ψ : X →* Y)

structure Stripped {X G : Type} [Group X] [Group G] (f : X →* G) (p z : ℕ) where
  B : Type
  [group : Group B]
  [finite : Finite B]
  down : X →* B
  primary : IsPGroup p down.ker
  onto : Surjective down
  u : B →* G
  projection : Surjective u
  central : u.ker ≤ center B
  size : Nat.card u.ker ≤ z
  agrees : ∀ x, u (down x) = f x

attribute [instance] Stripped.group Stripped.finite

theorem strip_exists (hf : Surjective f) (hp : IsPGroup p (f.ker.map ψ))
    (hc : ψ.ker ≤ center X) :
    Nonempty (Stripped f p (Nat.card ψ.ker)) := by
  let S : Sylow p f.ker := Sylow.nonempty.some
  let D := sylowPart f.ker S
  let _ : D.Normal := sylowPart_normal f.ker S ψ hp (inf_le_right.trans hc)
  have hd : D ≤ f.ker := map_subtype_le _
  let u := QuotientGroup.lift D f hd
  have hu (x : X) : u (QuotientGroup.mk' D x) = f x := rfl
  obtain ⟨hz,hm⟩ := remaining_kernel f ψ D u hu hc (sylow_split f ψ hp S)
  refine ⟨{
    B := X ⧸ D, down := QuotientGroup.mk' D, primary := ?_,
    onto := QuotientGroup.mk'_surjective D, u := u,
    projection := QuotientGroup.lift_surjective_of_surjective D f hf hd,
    central := hz, size := hm, agrees := hu }⟩
  rw [QuotientGroup.ker_mk']
  exact sylowPart_primary f.ker S

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

