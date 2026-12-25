module

public import GIReduce.LogSquared.Positions.TreeDualCombine

@[expose] public section

/-! # An arbitrary displayed section of the coordinate-kernel map -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup Function
open GI.Abelian.Heavy.Normalizer GI.Service
open scoped _root_.Classical
variable {A X : Type} [Group X] {S : A → Type} [∀ i, Group (S i)]
    (u : ∀ i, X →* S i)

structure Pick where
  index : ↥(leaders u) ↪ A
  eq : ∀ a, (u (index a)).ker = a.val

namespace Pick
variable (k : Pick u)

def diagonalAt := MonoidHom.pi fun a => u (k.index a)

theorem kernel : (k.diagonalAt u).ker = (diagonal u).ker := by
  ext x
  rw [diagonal_iff]
  rw [MonoidHom.mem_ker,funext_iff]
  constructor
  · intro h i
    let a : ↥(leaders u) := ⟨(u i).ker,i,rfl⟩
    have hx : x ∈ (u (k.index a)).ker := h a
    rw [k.eq] at hx
    exact hx
  exact fun h a => h _

theorem onto [Finite A] [∀ i, IsSimpleGroup (S i)] [∀ i, Group.IsPerfect (S i)]
    (hu : ∀ i, Surjective (u i)) : Surjective (k.diagonalAt u) := by
  intro t
  obtain ⟨x,hx⟩ := Simple.independent (fun a => u (k.index a)) Set.univ
    Set.finite_univ (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun a _ => hu _) (fun a _ b _ he => Subtype.ext
      ((k.eq a).symm.trans (he.trans (k.eq b)))) t
  exact ⟨x,funext fun a => hx a (Set.mem_univ _)⟩

end Pick

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
