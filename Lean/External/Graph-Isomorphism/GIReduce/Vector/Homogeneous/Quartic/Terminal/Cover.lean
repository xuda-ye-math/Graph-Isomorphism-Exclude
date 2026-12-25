module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Terminal.Substitute
public import GITheory.Bound.Cyclic.Wreath

@[expose] public section

/-!
# A terminal top with a nontrivial denominator

The degree parameter of the presentation can be as large as the
permutation domain. Only the denoted quotient has to belong to the
bounded class. The three input lists are compressed on the presentation
and retained in that same domain.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {k s d : ℕ}
    {R : Numbered k s G} {μ : G →* L}

structure Hint (d : ℕ) (R : Numbered k s G) (μ : G →* L) where
  onto : Function.Surjective μ
  bounded : GammaHat d L
  relations : List G
  invisible : listGroup relations = μ.ker
  lifts : List G
  normal : (listGroup (lifts.map μ)).Normal
  cyclic : IsCyclic (listGroup (lifts.map μ))

namespace Hint

variable (H : Hint d R μ)

def compress (R : Numbered k s G) (l : List G) :=
  (Fibers.compress R l).map R.equiv.toMonoidHom

theorem compressed (R : Numbered k s G) (l : List G) :
    listGroup (compress R l) = (listGroup l).map R.equiv.toMonoidHom := by
  rw [compress,listGroup_map,Fibers.compress_exact]

theorem length (R : Numbered k s G) (l : List G) : (compress R l).length ≤ s^2 := by
  rw [compress,List.length_map]
  exact Fibers.compress_length _ _

def read (R : Numbered k s G) (μ : G →* L) := μ.comp R.equiv.symm.toMonoidHom

theorem read_encode (g : G) : read R μ (R.equiv g) = μ g :=
  congrArg μ (R.equiv.symm_apply_apply g)

theorem denominator (R : Numbered k s G) (μ : G →* L) :
    μ.ker.map R.equiv.toMonoidHom = (read R μ).ker := by
  ext x
  obtain ⟨g,rfl⟩ := R.equiv.surjective x
  rw [MonoidHom.mem_ker,read_encode]
  exact ⟨fun ⟨y,hy,he⟩ => (R.equiv.injective he) ▸ MonoidHom.mem_ker.mp hy,
    fun h => ⟨g,MonoidHom.mem_ker.mpr h,rfl⟩⟩

def cover : Cover (Fin s) where
  group := R.action.range
  generators := compress R R.gens
  generated := by
    rw [compressed,R.generated]
    exact Subgroup.map_top_of_surjective _ R.equiv.surjective
  denominator := (read R μ).ker
  normal := inferInstance
  relations := compress R H.relations
  denominator_generated := by rw [compressed,H.invisible,denominator]

noncomputable def decode : H.cover.denote ≃* L :=
  QuotientGroup.quotientKerEquivOfSurjective (read R μ) (H.onto.comp R.equiv.symm.surjective)

theorem decode_project (g : G) : H.decode (H.cover.project (R.equiv g)) = μ g :=
  read_encode g

theorem project_eq (g : G) :
    H.cover.project (R.equiv g) = H.decode.symm (μ g) :=
  H.decode.injective ((H.decode_project g).trans (H.decode.apply_symm_apply _).symm)

theorem subgroup :
    listGroup ((compress R H.lifts).map H.cover.project) =
      (listGroup (H.lifts.map μ)).map H.decode.symm.toMonoidHom := by
  erw [listGroup_map H.cover.project,compressed,Subgroup.map_map,listGroup_map μ,Subgroup.map_map]
  exact congrArg (Subgroup.map · (listGroup H.lifts)) (MonoidHom.ext H.project_eq)

def top : TopBase d where
  degree := s
  cover := H.cover
  classBound := GammaHat.of_surjective H.decode.symm.toMonoidHom H.decode.symm.surjective H.bounded
  cyclicLifts := compress R H.lifts
  normal := by
    rw [H.subgroup]
    exact H.normal.map _ H.decode.symm.surjective
  cyclic := by
    rw [H.subgroup]
    let _ := H.cyclic
    exact isCyclic_of_surjective _
      (H.decode.symm.toMonoidHom.subgroupMap_surjective (listGroup (H.lifts.map μ)))

theorem order : Nat.card H.top.cover.denote = Nat.card L := Nat.card_congr H.decode.toEquiv

theorem index : H.top.logIndex = Nat.clog 2 (listGroup (H.lifts.map μ)).index := by
  change Nat.clog 2 (Nat.card (H.top.cover.denote ⧸ H.top.subgroup)) = _
  rw [← Subgroup.index_eq_card]
  change Nat.clog 2 (listGroup ((compress R H.lifts).map H.cover.project)).index = _
  erw [H.subgroup,Subgroup.index_map_of_bijective H.decode.symm.bijective]

end Hint
end GI.Vector.Homogeneous.Terminal
