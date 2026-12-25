module

public import GIReduce.LogSquared.Positions.TreeDualGate

@[expose] public section

/-!
# Select one occurrence per diagonal with the full kernel unchanged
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
variable {A X : Type} [Group X] {S : A → Type} [∀ i, Group (S i)]
    (u : ∀ i, X →* S i)

def leaders := (Set.range fun i => (u i).ker : Set (Subgroup X))

instance leadersFinite [Finite A] : Finite ↥(leaders u) :=
  Set.finite_range _

def occurrence : ↥(leaders u) ↪ A where
  toFun a := Classical.choose a.property
  inj' := by
    intro a b he
    exact Subtype.ext ((Classical.choose_spec a.property).symm.trans
      ((congrArg (fun i => (u i).ker) he).trans (Classical.choose_spec b.property)))

theorem occurrence_eq (a : ↥(leaders u)) : (u (occurrence u a)).ker = a.val :=
  Classical.choose_spec a.property

def diagonal := MonoidHom.pi fun a => u (occurrence u a)

theorem diagonal_iff (x : X) : x ∈ (diagonal u).ker ↔ ∀ i, u i x = 1 := by
  rw [MonoidHom.mem_ker,funext_iff]
  constructor
  · intro h i
    let a : ↥(leaders u) := ⟨(u i).ker,i,rfl⟩
    have hx : x ∈ (u (occurrence u a)).ker := h a
    rw [occurrence_eq] at hx
    exact hx
  exact fun h a => h _

theorem diagonal_onto [Finite A] [∀ i, IsSimpleGroup (S i)] [∀ i, Group.IsPerfect (S i)]
    (hu : ∀ i, Surjective (u i)) : Surjective (diagonal u) := by
  intro t
  obtain ⟨x,hx⟩ := Simple.independent (fun a => u (occurrence u a)) Set.univ
    Set.finite_univ (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun a _ => hu _) (fun a _ b _ he => Subtype.ext
      ((occurrence_eq u a).symm.trans (he.trans (occurrence_eq u b)))) t
  exact ⟨x,funext fun a => hx a (Set.mem_univ _)⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

