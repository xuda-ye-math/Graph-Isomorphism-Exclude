module

public import GITheory.LogSquared.Positions.MoveImage
public import GITheory.Abelian.Heavy.Radical

@[expose] public section

/-!
# A perfect lift detects exactly one axis modulo a solvable kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup


namespace Movement

variable {H K I : Type} [Group H] [Group K] {T : I → Type} [∀ i, Group (T i)]
    (p : H →* ∀ i, T i) (i : I)

def pureAt (P : Subgroup H) := ∀ j, j ≠ i → P ≤ (coord p j).ker

theorem pure_kernel (hp : Surjective p) :
    (project p (fun j => j ≠ i)).ker.map (coord p i) = ⊤ := by
  classical
  apply top_unique
  intro t _
  obtain ⟨x,hx⟩ := hp (Function.update (1 : ∀ i, T i) i t)
  refine ⟨x,MonoidHom.mem_ker.mpr (funext fun j => ?_),?_⟩
  · change p x j.val = 1
    rw [hx,Function.update_of_ne j.property]; rfl
  change p x i = t
  rw [hx,Function.update_self]

variable [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)] [Group.IsSolvable p.ker]

theorem survives (hp : Surjective p) (P : Subgroup H) [Group.IsPerfect P] (hP : pureAt p i P)
    (f : H →* K) (hn : ¬ P ≤ f.ker) : f.ker ≤ (coord p i).ker := by
  by_contra he
  have h := Simple.map_inf (coord p i) _ _ (Simple.map_ker_eq_top (coord p i)
    (coord_surjective hp i) f he) (pure_kernel p i hp)
  apply hn
  apply GI.Abelian.Heavy.perfect_le_of_image_le (f := p)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,ho⟩,heq⟩ := h.ge (mem_top (coord p i x))
  refine ⟨y,hy,funext fun j => ?_⟩
  by_cases hji : j = i
  · subst j; exact heq
  have ha : p y j = 1 := congrFun (MonoidHom.mem_ker.mp ho) (⟨j,hji⟩ : {j // j ≠ i})
  exact ha.trans (MonoidHom.mem_ker.mp (hP j hji hx)).symm

end Movement

end GI.LogSquared.Positions
end

