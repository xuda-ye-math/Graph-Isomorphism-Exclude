module

public import GIReduce.LogSquared.Positions.BlockScalarLine

@[expose] public section

/-!
# Exact solution set of the cyclic comparison on the homogeneous line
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

variable [Algebra k A] [IsScalarTower k A Z]

variable (s t : Split p)

def task := scalarTask (D.homogeneous s) (0,1) (shift t s,1)

theorem task_iff (g : G) : g ∈ D.task s t ↔ (D.send g s).lift = t.lift := by
  rw [task, scalar_eq, Set.mem_ofPred_eq, D.homogeneous_apply, ← D.translation]
  constructor
  · rintro ⟨a, ha⟩
    have hv : (a : k) * 1 = 1 := congrArg Prod.snd ha
    rw [mul_one] at hv
    rw [hv, one_smul] at ha
    exact congrArg Prod.fst ha
  · intro he
    exact ⟨1, by rw [he, Units.val_one, one_smul]⟩

omit [Algebra k A] [IsScalarTower k A Z] in
theorem send_range (g : G) :
    ((D.send g s).lift.range : Set Z) = (D.high g) '' (s.lift.range : Set Z) := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := (D.low g).surjective v
    exact ⟨_, ⟨w,rfl⟩, (D.move_low g s.lift w).symm⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,D.move_low g s.lift v⟩

theorem task_set :
    D.task s t = {g | (D.high g) '' (s.lift.range : Set Z) = (t.lift.range : Set Z)} := by
  ext g
  rw [D.task_iff, ← Split.unique, Set.mem_ofPred_eq, ← D.send_range]
  exact SetLike.coe_injective.eq_iff.symm

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

