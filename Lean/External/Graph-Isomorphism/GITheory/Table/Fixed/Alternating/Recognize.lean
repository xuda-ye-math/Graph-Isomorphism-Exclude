module

public import GITheory.Table.Fixed.Alternating.Action
public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Constructive recognition from one three-cycle

Use the reconstructed permutation action on both sides of the graph
of the homomorphism. Sifting on this graph supplies the inverse on
every alternating permutation. The supplied witness is used in proofs
only, including the proofs of faithfulness of both actions.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Tables.Label.Decode

theorem graph_generates {G H : Type} [Group G] [Group H] (f : G →* H) (l : List G)
    (hl : listGroup l = ⊤) :
    listGroup (l.map fun g => (g,f g)) = equalPairs f (MonoidHom.id H) := by
  change listGroup (l.map ((MonoidHom.id G).prod f)) = _
  rw [listGroup_map,hl,Subgroup.map_top]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  intro hp
  exact ⟨p.1,Prod.ext rfl hp⟩

namespace Sample

variable {T : Type} [Group T] [DecidableEq T] {d : ℕ} (z : Sample T d)

abbrev natural := RightAction.ofPerm (Alt z.points.length).subtype

abbrev recovered := RightAction.ofPerm ((Alt z.points.length).subtype.comp z.hom)

theorem faithful : Function.Injective z.recovered.toPerm := by
  rw [recovered,RightAction.toPerm_ofPerm]
  exact (Alt z.points.length).subtype_injective.comp z.hom_bijective.1

def graph := z.generators.map fun g => (g,z.hom g)

theorem graph_length : z.graph.length = z.generators.length := List.length_map _

def inverse (g : Alt z.points.length) : T :=
  Paired.lift z.recovered z.natural (List.finRange z.points.length)
    (List.finRange z.points.length) z.graph g

theorem right (g : Alt z.points.length) : z.hom (z.inverse g) = g :=
  Paired.lift_correct z.recovered z.natural _ _ List.mem_finRange List.mem_finRange
    z.faithful (by rw [natural,RightAction.toPerm_ofPerm]; exact (Alt _).subtype_injective)
    _ (graph_generates z.hom z.generators z.generated) g (z.hom_bijective.2 _)

def recognize : T ≃* Alt z.points.length where
  toFun := z.hom
  invFun := z.inverse
  left_inv _ := z.hom_bijective.1 (z.right _)
  right_inv := z.right
  map_mul' := map_mul _

end Sample

end GI.Tables.Fixed.Recognition
