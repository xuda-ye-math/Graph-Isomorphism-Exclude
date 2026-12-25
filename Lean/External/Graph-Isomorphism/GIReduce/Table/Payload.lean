module

public import GIReduce.Table.Reduction
public import GIReduce.Graph.RequestEncoding

@[expose] public section

/-!
# The graph payload as an explicit compatible table

The disjoint union of both permutation domains is faithful, including
when either domain is empty. The row action is the second projection of
the same subgroup. The result is returned in the original paired numbering.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G]

def inside (K : Subgroup G) (l : List G) (h : listGroup l = K) : List K :=
  l.attach.map fun x => ⟨x.val, h ▸ (show x.val ∈ listGroup l from Subgroup.subset_closure x.property)⟩

theorem inside_map (K : Subgroup G) (l : List G) (h : listGroup l = K) :
    (inside K l h).map K.subtype = l := by
  rw [inside, List.map_map]
  change l.attach.map (fun x => id x.val) = _
  rw [List.attach_map_val, List.map_id]

theorem inside_generates (K : Subgroup G) (l : List G) (h : listGroup l = K) :
    listGroup (inside K l h) = ⊤ := by
  apply Subgroup.map_injective K.subtype_injective
  rw [← listGroup_map, inside_map, h, Subgroup.map_top, Subgroup.subtype_range]

def asGenerators (K : Subgroup G) (l : List G) (h : listGroup l = K) : Graph.Generators K :=
  ⟨inside K l h, inside_generates K l h⟩

end GI.Tables

namespace GI.Graph.Payload

open GI.Faithful GI.Tables

variable {d : ℕ} (w : Payload)

abbrev baseGroup := listGroup w.body.1

def pairedAction : w.baseGroup →* Equiv.Perm (Fin (w.p + w.x)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp w.baseGroup.subtype)

theorem paired_injective : Function.Injective w.pairedAction := by
  intro g h e
  exact w.baseGroup.subtype_injective
    (Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective e))

def base (h : GammaHat d w.baseGroup) : Numbered d (w.p + w.x) w.baseGroup where
  action := w.pairedAction
  injective := w.paired_injective
  gens := inside w.baseGroup w.body.1 rfl
  generated := inside_generates _ _ rfl
  classBound := h

theorem base_length (h : GammaHat d w.baseGroup) : (w.base h).gens.length = w.body.1.length := by
  simp only [base, inside, List.length_map, List.length_attach]

def rowAction : RightAction w.baseGroup (Fin w.x) :=
  (acting w.p w.x).comap w.baseGroup.subtype

theorem solution_map :
    (w.rowAction.colorStabilizer w.body.2).map w.baseGroup.subtype = w.answer := by
  change (((acting w.p w.x).colorStabilizer w.body.2).comap w.baseGroup.subtype).map _ = _
  rw [Subgroup.map_comap_eq, Subgroup.subtype_range]
  rfl

def table (h : GammaHat d w.baseGroup) : Tables.Input w.baseGroup :=
  Tables.string (w.base h) w.rowAction w.body.2 w.body.2

def ambient (a : Tables.Answer w.baseGroup) : List (PermPair w.p w.x) :=
  (Tables.generators a).map w.baseGroup.subtype

theorem ambient_exact (h : GammaHat d w.baseGroup) {a : Tables.Answer w.baseGroup}
    (ha : (w.table h).Good (w.p + w.x) a) :
    listGroup (w.ambient a) = w.answer := by
  rw [ambient, listGroup_map,
    string_generators (w.base h) w.rowAction w.body.2 ha, w.solution_map]

theorem ambient_length (h : GammaHat d w.baseGroup) {a : Tables.Answer w.baseGroup}
    (ha : (w.table h).Good (w.p + w.x) a) :
    (w.ambient a).length ≤ (w.p + w.x) ^ 2 := by
  rw [ambient, List.length_map]
  exact Tables.generators_length ha

def size : ℕ := 16 + w.encode.length

theorem min_size : 16 ≤ w.size := Nat.le_add_right _ _

theorem size_inputs : w.p + w.x + 2 + w.body.1.length ≤ w.size := by
  simp only [size, encode, bodyCodec, Codec.pair, Codec.list, List.length_append, Codec.nat_length]
  omega

theorem table_size (h : GammaHat d w.baseGroup) :
    (w.table h).measure (w.base h) ≤ w.size ^ 14 := by
  have hw := w.size_inputs
  apply string_size _ _ _ _ w.min_size (by omega) (by omega)
  rw [base_length]
  omega

end GI.Graph.Payload
