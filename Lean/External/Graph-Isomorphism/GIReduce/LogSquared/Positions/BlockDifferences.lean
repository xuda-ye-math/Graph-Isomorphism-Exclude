module

public import GIReduce.LogSquared.Positions.BlockTwisted

@[expose] public section

/-!
# Differences of sections and the induced action on maps into the kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module GI.FiniteAlgebra
variable {A Z V G k : Type} [Ring A] [Group G] [Field k]
    [AddCommGroup Z] [Module A Z] [Module k Z]
    [AddCommGroup V] [Module A V] [Module k V] {p : Z →ₗ[A] V}

namespace Lifts
variable (D : Lifts k G p)

def shift (s t : Split p) : V →ₗ[A] p.ker :=
  (s.lift - t.lift).codRestrict p.ker (by
    intro v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, s.right, t.right, sub_self])

theorem shift_apply (s t : Split p) (v : V) :
    (shift s t v : Z) = s.lift v - t.lift v := rfl

def send (g : G) (s : Split p) : Split p where
  lift := D.move g s.lift
  right v := by
    obtain ⟨v,rfl⟩ := (D.low g).surjective v
    rw [D.move_low, D.square, s.right]

def image (g : G) (f : V →ₗ[A] p.ker) : V →ₗ[A] p.ker :=
  (D.move g (p.ker.subtype.comp f)).codRestrict p.ker (by
    intro v
    obtain ⟨v,rfl⟩ := (D.low g).surjective v
    rw [LinearMap.mem_ker, D.move_low, D.square]
    exact (congrArg (D.low g) ((f v).property : p (f v) = 0)).trans (map_zero _))

theorem image_low (g : G) (f : V →ₗ[A] p.ker) (v : V) :
    (D.image g f (D.low g v) : Z) = D.high g (f v) :=
  D.move_low g _ v

theorem image_move (g : G) (f : V →ₗ[A] p.ker) :
    p.ker.subtype.comp (D.image g f) = D.move g (p.ker.subtype.comp f) := rfl

theorem subtype_inj : Function.Injective (fun f : V →ₗ[A] p.ker => p.ker.subtype.comp f) := by
  intro f t he
  apply LinearMap.ext
  intro v
  exact Subtype.ext (LinearMap.congr_fun he v)

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

