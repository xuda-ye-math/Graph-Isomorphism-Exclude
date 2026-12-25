module

public import Isomorphism.First.Alternative.Kernel.Suffix
public import Isomorphism.First.Alternative.Promotion.Visible

@[expose] public section

/-!
# The small generating list obtained from the prefix table

The disjoint domain carries the block action followed by the original
action. Its prefix stabilizer is exactly the original block kernel
with a fixed prefix. Removing that prefix and compressing therefore
gives valid replacement generators for every terminal.
-/

noncomputable section
namespace GI.RAM.FrameTable.Kernel

open GraphIso GI.Faithful

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

def embedding : x.cover.group →* Window.Table (t.m+x.degree) where
  toFun g := extendPerm (t.action.toPerm g) g.val
  map_one' := by rw [map_one]; exact extendPerm_one
  map_mul' g h := by rw [map_mul]; exact extendPerm_mul _ _ _ _

def extended := x.cover.generators.map (embedding t)

def fixed := Kernel.prefix t.m (extended t)

def stripped := (fixed t).map (suffix t.m x.degree)

def computed := compressGenerators (stripped t)

theorem fixes (g : x.cover.group) :
    (∀ i : Fin (t.m+x.degree), i.val < t.m → embedding t g i = i) ↔
      g ∈ t.action.toPerm.ker := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    apply Equiv.ext
    intro i
    have he := congrArg Fin.val (h (Fin.castAdd x.degree i) i.isLt)
    change (extendFun (t.action.toPerm g) g.val (Fin.castAdd x.degree i)).val = _ at he
    rw [extendFun_castAdd] at he
    exact Fin.ext he
  intro h i hi
  apply Fin.ext
  change (extendFun (t.action.toPerm g) g.val i).val = _
  rw [extendFun_lt _ _ hi,h]
  rfl

theorem embedding_eq (g : x.cover.group) (hg : g ∈ t.action.toPerm.ker) :
    embedding t g = pad t.m x.degree g.val := by
  change extendPerm (t.action.toPerm g) g.val = extendPerm 1 g.val
  rw [MonoidHom.mem_ker.mp hg]

theorem fixed_group :
    listGroup (fixed t) =
      (t.action.toPerm.ker.map x.cover.group.subtype).map (pad t.m x.degree) := by
  ext u
  rw [fixed,prefix_group _ _ (Nat.le_add_right _ _),extended,listGroup_map,x.cover.generated]
  constructor
  · rintro ⟨⟨g,_,rfl⟩,hf⟩
    have hg := (fixes t g).mp hf
    exact ⟨g.val,⟨g,hg,rfl⟩,(embedding_eq t g hg).symm⟩
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    erw [← embedding_eq t g hg]
    exact ⟨⟨g,Subgroup.mem_top _,rfl⟩,(fixes t g).mpr hg⟩

theorem computed_group :
    listGroup (computed t) = t.action.toPerm.ker.map x.cover.group.subtype := by
  rw [computed,listGroup_compressGenerators]
  exact unpad _ _ _ _ (fixed_group t)

theorem computed_length : (computed t).length ≤ x.degree^2 := by
  have h := compressGenerators_length (MonoidHom.id (Window.Table x.degree))
    Function.injective_id (stripped t)
  simpa only [computed,Nat.card_fin,pow_two] using h

theorem computed_le : listGroup (computed t) ≤ x.cover.group := by
  rw [computed_group]
  rintro _ ⟨g,_,rfl⟩
  exact g.property

def installed : Terminal x p :=
  { t with
    gens := Service.liftList x.cover.group (computed t) (computed_le t)
    generated := by
      apply Subgroup.map_injective x.cover.group.subtype_injective
      rw [← listGroup_map,Service.liftList_map,computed_group]
    short := by rw [Service.liftList_length]; exact computed_length t }

theorem installed_kernel : Promotion.kernel (installed t) = computed t :=
  Service.liftList_map _ _ (computed_le t)

theorem installed_cell : (installed t).cell = t.cell := rfl

theorem installed_action : (installed t).action = t.action := rfl

end GI.RAM.FrameTable.Kernel
