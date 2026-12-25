module

public import GIReduce.LogSquared.Tables.Choices

@[expose] public section

/-!
# Lifted subproducts from lists of generators

The factors can overlap in a subgroup acting trivially on the rows.
Neither direct product coordinates on the presenting group nor a
choice of compatible sections of quotient maps is used.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

structure Parts (τ : RightAction G (Fin k)) where
  gens : Fin k → List G
  permuted : ∀ i g h, h ∈ listGroup (gens i) →
    g⁻¹ * h * g ∈ listGroup (gens (τ.act i g))
  fixed : ∀ i, listGroup (gens i) ≤ τ.toPerm.ker

namespace Parts

variable (F : Parts τ)

def generators (I : Finset (Fin k)) : List G :=
  ((List.finRange k).filter (fun i => decide (i ∈ I))).flatMap F.gens

def part (I : Finset (Fin k)) := listGroup (F.generators I)

theorem part_le (I : Finset (Fin k)) (H : Subgroup G) :
    F.part I ≤ H ↔ ∀ i ∈ I, listGroup (F.gens i) ≤ H := by
  simp only [part,listGroup,Subgroup.closure_le,generators,Set.subset_def,Set.mem_ofPred_eq,
    List.mem_flatMap,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact ⟨fun h i hi g hg => h g ⟨i,hi,hg⟩,by rintro h g ⟨i,hi,hg⟩; exact h i hi g hg⟩

theorem contains {I : Finset (Fin k)} {i : Fin k} (h : i ∈ I) :
    listGroup (F.gens i) ≤ F.part I :=
  (F.part_le _ _).mp le_rfl i h

theorem mono {I J : Finset (Fin k)} (h : I ⊆ J) : F.part I ≤ F.part J :=
  (F.part_le _ _).mpr fun _ hi => F.contains (h hi)

theorem empty : F.part ∅ = ⊥ :=
  bot_unique ((F.part_le _ _).mpr fun i hi => (Finset.notMem_empty i hi).elim)

theorem kernel (I : Finset (Fin k)) : F.part I ≤ τ.toPerm.ker :=
  (F.part_le _ _).mpr fun i _ => F.fixed i

theorem transport (I : Finset (Fin k)) (g h : G) (hh : h ∈ F.part I) :
    g⁻¹ * h * g ∈ F.part ((Subset.action τ).act I g) := by
  let H := F.part ((Subset.action τ).act I g)
  have hs : F.part I ≤ H.comap (MulAut.conj g⁻¹).toMonoidHom := by
    apply (F.part_le _ _).mpr
    intro i hi x hx
    change (MulAut.conj g⁻¹) x ∈ H
    rw [MulAut.conj_apply,inv_inv]
    exact F.contains (Subset.act_mem τ hi g) (F.permuted i g x hx)
  have he : (MulAut.conj g⁻¹) h ∈ H := hs hh
  rwa [MulAut.conj_apply,inv_inv] at he

theorem join (z : Mark k j) :
    F.part (upper z).val = listGroup (F.gens (slot z)) ⊔ F.part (lower z).val := by
  apply le_antisymm
  · apply (F.part_le _ _).mpr
    intro i hi
    by_cases he : i = slot z
    · subst i
      exact le_sup_left
    exact (F.contains (I := (lower z).val) (Finset.mem_erase.mpr ⟨he,hi⟩)).trans le_sup_right
  exact sup_le (F.contains z.property) (F.mono (Finset.erase_subset _ _))

end Parts
end Flags
end GI.LogSquared.Star
