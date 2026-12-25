module

public import GIMachine.First.Adjusted.Scope
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Compressing stabilizer columns through their faithful projection

The reduced pair list is determined by compressing the first coordinates
and lifting through the original pairs. The matrix degree does not
enter the membership decisions.
-/

namespace GI.RAM.First.Adjusted

open GI.Tables GI.Faithful

variable {s q : ℕ}

structure Reduction (ps ys : Tables.Columns s q) : Prop where
  faithful : Set.InjOn Prod.fst (listGroup ps : Set (Perm s × Perm q))
  inside : ∀ y ∈ ys, y ∈ listGroup ps
  compressed : ys.map Prod.fst = compressGenerators (ps.map Prod.fst)

theorem of_scope {G H : Type} [Group G] [Group H] {d : ℕ}
    {R : Numbered d s G} (S : Fixed.Scope R H) (ρ : RightAction H (Fin q)) :
    Reduction (S.gens.map (S.raw.action.prod ρ.toPerm))
      (S.base.gens.map (S.base.action.prod ρ.toPerm)) := by
  let f := S.raw.action.prod ρ.toPerm
  have hr : listGroup (S.gens.map f) = f.range := by
    rw [listGroup_map, S.generated, Subgroup.map_top]
  constructor
  · rw [hr]
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ e
    exact congrArg f (S.raw.injective e)
  · rw [hr]
    intro y hy
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨g,rfl⟩
  · rw [List.map_map, List.map_map]
    exact (Window.compress_map S.raw.action S.raw.injective (Fibers.member_spec S.raw)
      groupMember_spec S.gens).symm

theorem of_residual {G : Type} [Group G] {d a : ℕ} {R : Numbered d s G}
    {t : Input G} (x : Residual R t a) :
    Reduction (Blocks.raw R x.p x.a x.c x.u).stabilizers
      (x.scope.base.gens.map (x.scope.base.action.prod x.action.toPerm)) :=
  of_scope x.scope x.action

end GI.RAM.First.Adjusted
