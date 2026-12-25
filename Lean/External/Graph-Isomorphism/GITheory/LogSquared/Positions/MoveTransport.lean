module

public import GITheory.LogSquared.Positions.MoveJoint

@[expose] public section

/-!
# Permutation symmetry above a solvable kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

variable {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : Y →* ∀ i, T i) [Group.IsSolvable p.ker]
    (hp : Surjective p) [∀ i, Group.IsPerfect (B i)] (hb : ∀ i, B i ≤ Y)
    (ha : SimpleFlag ρ Y A)

/-- Only the pure supports of conjugates matter, even for noncanonical lifts. -/
def Permutes (F : I → Finset I) : Prop :=
  ∀ i, ∀ x ∈ F i, ∃ (g : G) (σ : Equiv.Perm I),
    g ∈ Subgroup.normalizer (Y : Set G) ∧ σ i = x ∧
    ∀ l, pureAt p (σ l) (((B l).map (MulAut.conj g).toMonoidHom).subgroupOf Y)

omit [Fintype I] in
include hp hb ha in
theorem transport (F : I → Finset I)
    (hn : ∀ i, ¬ (B i).subgroupOf Y ≤ (coord p i).ker) (ht : Permutes Y B p F) :
    Symmetric ρ Y A B F := by
  intro i x hx
  obtain ⟨g,σ,hg,he,hp'⟩ := ht i x hx
  refine ⟨g,σ,hg,he,?_⟩
  intro j l hs
  let P := (B l).map (MulAut.conj g).toMonoidHom
  have hP : P ≤ Y := by
    rintro _ ⟨a,ha',rfl⟩
    exact (hg a).mp (hb l ha')
  have : Group.IsPerfect P := Group.IsPerfect.ofSurjective
    ((MulAut.conj g).toMonoidHom.subgroupMap_surjective (B l))
  have := perfect_inside Y hP
  apply (step_ker ρ Y (ha j) hP).mpr
  by_contra h
  exact hn (σ l) (((step_ker ρ Y (ha j) (hb (σ l))).mp hs).trans
    (survives p (σ l) hp _ (hp' l) _ h))

end Movement

end GI.LogSquared.Positions
end

