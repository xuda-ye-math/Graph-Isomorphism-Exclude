module

public import GIReduce.Bound.Ordinary.Enlarge.Presented

@[expose] public section

/-!
# Generator lists of the enlargement and its denominator

The patch list generates the top kernel. Add the original lifts
for the full group. For the denominator take the images of all
sifted support lists before enlarging.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

private theorem flat_eq {H : Type} [Group H] (f : Fin k → List H) :
    listGroup ((List.finRange k).flatMap f) = ⨆ i, listGroup (f i) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    have he : listGroup (f i) ≤ ⨆ i, listGroup (f i) := le_iSup (fun j => listGroup (f j)) i
    exact he (Subgroup.subset_closure hi)
  apply iSup_le
  intro i
  apply (Subgroup.closure_le _).mpr
  exact fun _ hg => Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hg⟩)

theorem pieces_eq : listGroup x.pieces = x.P.read.ker := by
  rw [pieces,flat_eq,x.P.kernel_generated]
  exact iSup_congr x.partList_eq

theorem complete_eq : listGroup x.complete = ⊤ := by
  rw [complete,listGroup_append,x.pieces_eq,lifts,listGroup_map,x.generated,
    Subgroup.map_top,x.P.top_generated]

theorem relations_eq : listGroup x.relations = x.P.denominator := by
  rw [relations,flat_eq,x.P.denominator_eq]
  exact iSup_congr x.localRelations_eq

def permutation : x.P.hull →* Perm (s+n) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp ((x.numbered.action.comp x.P.read).prod x.P.value))

theorem permutation_injective : Function.Injective x.permutation := by
  intro g h he
  have hh := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective he)
  have h₂ : x.P.value g = x.P.value h := congrArg (fun p : Perm s × Perm n => p.2) hh
  exact x.P.ext (x.numbered.injective (congrArg Prod.fst hh))
    (Equiv.Perm.ext_iff.mp h₂)

def enlargement : Numbered d (s+n) x.P.hull where
  action := x.permutation
  injective := x.permutation_injective
  gens := x.complete
  generated := x.complete_eq
  classBound := x.P.hull_class x.numbered.classBound x.bounded

end GI.Faithful.Linked.Presented
