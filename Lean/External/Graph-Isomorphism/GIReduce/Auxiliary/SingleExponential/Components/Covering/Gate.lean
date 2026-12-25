module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Restrict

@[expose] public section

/-!
# A generator test for membership in the matching subgroup

Intersect the given subgroup with the setwise stabilizer of the
prefix. Its index there is bounded by the number of masks. The
images of the resulting generators under restriction suffice for
every subsequent membership check at this prefix.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches
open scoped Classical

variable {G : Type*} [Group G] {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (t : ℕ)

def stableTest (g : G) := decide (g ∈ stable π t)

theorem stableTest_iff (g : G) : stableTest π t g = true ↔ g ∈ stable π t :=
  by rw [stableTest,decide_eq_true_eq]

theorem stable_index : (stable π t).index ≤ 2^s := by
  simpa only [Subgroup.relIndex_top_right,Fintype.card_fin] using
    mask_index π ⊤ (initial s t)

def sections (l : List G) :=
  smallGenerators (stable π t) (stableTest π t) (stableTest_iff π t) l (2^s)

def blocks (l : List G) := (sections π t l).map (restricted π t)

theorem sections_top [Finite G] (l : List G) (hl : listGroup l = ⊤) :
    listGroup (sections π t l) = stable π t :=
  (smallGenerators_spec _ _ _ l _ hl (stable_index π t)).1

theorem blocks_top [Finite G] (l : List G) (hl : listGroup l = ⊤) :
    listGroup (blocks π t l) = (block π t).range := by
  let d := inside (stable π t) (sections π t l) (sections_top π t l hl)
  have e : blocks π t l = d.map (block π t) := by
    rw [blocks,← inside_map _ _ (sections_top π t l hl),List.map_map]
    refine List.map_congr_left fun g _ => ?_
    exact dite_eq_left g.property
  rw [e,listGroup_map,show listGroup d = ⊤ from inside_top _ _ _,MonoidHom.range_eq_map]

variable (K : Subgroup G) (k : List K)

theorem gate_iff [Finite G] (hk : listGroup k = ⊤) (g : G) :
    g ∈ level π K t ↔ g ∈ stable π t ∧
      restricted π t g ∈ listGroup (blocks (π.comp K.subtype) t k) := by
  rw [blocks_top _ _ _ hk]
  constructor
  · intro hg
    have h := gate_le π K _ hg
    obtain ⟨a,ha,e⟩ := hg
    have f := (restricted_eq π t h ha.2).mpr e
    refine ⟨h,⟨⟨a,ha.1⟩,ha.2⟩,?_⟩
    rw [f]
    apply Equiv.ext
    intro x
    rw [restricted_apply,ite_eq_left (show a ∈ stable π t from ha.2)]
    rfl
  · rintro ⟨h,⟨a,ha⟩,e⟩
    refine ⟨a.val,⟨a.property,ha⟩,(restricted_eq π t h ha).mp ?_⟩
    rw [← e]
    apply Equiv.ext
    intro x
    rw [restricted_apply,ite_eq_left (show K.subtype a ∈ stable π t from ha)]
    rfl

def gateTest (g : G) :=
  decide (g ∈ stable π t) && decide (restricted π t g ∈ listGroup (blocks (π.comp K.subtype) t k))

theorem gateTest_iff [Finite G] (hk : listGroup k = ⊤) (g : G) :
    gateTest π t K k g = true ↔ g ∈ level π K t := by
  rw [gateTest,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,gate_iff _ _ _ _ hk]

end GI.Auxiliary.SingleExponential.Components.Covering
