module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Stage
public import GIReduce.Vector.Homogeneous.Quartic.System.Residual
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.State

@[expose] public section

/-!
# Computing the radical used at a class-two stage

Run the projected radical computation in the full preimage of the
centralizer. Its projected subgroup equals the intersection for any
chief series, so its image in the kernel is normal upstairs. The list
returned in the original cover includes the entire invisible kernel.
-/

namespace GI.Vector.Homogeneous.Relative.CoreSearch

open GI.Quartic GI.Service Subgroup GI.Vector.Homogeneous.Relative.CoreRows
open GI.Vector.Homogeneous.Terminal.Radical

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w t} {E : Subgroup A.top.ker}

variable (a : Done (read A E) (Fintype.card P))

theorem projected (c : ChiefSeries (C A E) ⊤) :
    a.node.group.map (read A E) = c.intersection := by
  have := a.node.normal.map (read A E) (CoreRows.onto A)
  have := a.soluble
  apply le_antisymm (c.le_intersection _)
  have h := a.contains (c.intersection.comap (read A E)) inferInstance (by
    rw [map_comap_eq_self_of_surjective (CoreRows.onto A)]
    infer_instance)
  exact (map_comap_eq_self_of_surjective (CoreRows.onto A) c.intersection).ge.trans (map_mono h)

theorem inner (stage : CoreStage A.top.ker E) :
    InnerRadical A.top.ker E ((a.node.group.map (read A E)).map (C A E).subtype) := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup (C A E))
  rw [projected a c]
  exact stage.from_chief c

theorem restore :
    listGroup (a.node.gens.map (H A E).subtype) =
      A.full ((a.node.group.map (read A E)).map (C A E).subtype) := by
  have he : A.denote.comp (H A E).subtype =
      (A.top.ker.subtype.comp (C A E).subtype).comp (read A E) := rfl
  have hk : A.denote.ker ≤ a.node.group.map (H A E).subtype := by
    intro x hx
    let y : H A E := ⟨x,A.denote.ker_le_comap _ hx⟩
    exact ⟨y,a.hidden (MonoidHom.mem_ker.mpr (Subtype.ext (Subtype.ext
      (MonoidHom.mem_ker.mp hx)))),rfl⟩
  rw [listGroup_map,a.node.generated,← comap_map_eq_self hk,Subgroup.map_map,he,
    ← Subgroup.map_map,full,← Subgroup.map_map]

def radicalRows (stage : CoreStage A.top.ker E) : A.CoreRadical E where
  R := (a.node.group.map (read A E)).map (C A E).subtype
  info := inner a stage
  rows := ⟨_,restore a,by rw [List.length_map]; exact a.node.short⟩

end GI.Vector.Homogeneous.Relative.CoreSearch
