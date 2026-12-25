module

public import GIMachine.First.Quartic.Projection.Listed.Spread.Masks
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Order.Inherited
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Distinct

@[expose] public section

/-!
# Position masks relative to the current ordered domain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

structure Board where
  X : Type
  [finite : Fintype X]
  [eq : DecidableEq X]
  d : Subset.Domain X

namespace Board

attribute [instance] finite eq

variable (A : Board)

abbrev n := Fintype.card A.X

abbrev rank := Ordered.number A.d

abbrev slot := Ordered.slot A.d

def image (I : Finset A.X) := I.map A.rank.toEmbedding

def code (I : Finset A.X) := Listed.mask (A.image I)

theorem length (I : Finset A.X) : (A.code I).length = A.n := List.length_ofFn

theorem member (I : Finset A.X) (j : Fin A.n) : j ∈ A.image I ↔ A.slot j ∈ I := by
  simp only [image,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change A.rank.symm (A.rank y) ∈ I
    rwa [Equiv.symm_apply_apply]
  exact fun h => ⟨_,h,A.rank.apply_symm_apply _⟩

theorem recover (I : Finset A.X) : (A.image I).map A.slot = I := by
  ext x
  rw [Finset.mem_map]
  exact ⟨fun ⟨i,h,e⟩ => e ▸ (A.member I i).mp h,
    fun h => ⟨A.rank x,Finset.mem_map.mpr ⟨x,h,rfl⟩,A.rank.symm_apply_apply _⟩⟩

theorem ext_iff (I J : Finset A.X) : I = J ↔ ∀ j, j ∈ A.image I ↔ j ∈ A.image J := by
  rw [← Finset.ext_iff]
  exact ⟨fun e => congrArg A.image e,fun e => (A.recover I).symm.trans
    ((congrArg (Finset.map A.slot) e).trans (A.recover J))⟩

theorem union (I J : Finset A.X) : A.image (I ∪ J) = A.image I ∪ A.image J := by
  ext i
  simp only [Finset.mem_union,member]

theorem inside (I : Finset A.X) :
    A.d.inside I = ((GI.Faithful.Positions.numbers A.n).inside (A.image I)).map A.slot :=
  (congrArg A.d.inside (A.recover I)).symm.trans (Ordered.inside A.d _)

end Board

abbrev board (a : Local.Task) : Board where
  X := a.N.X
  d := a.N.R.positionsDomain

abbrev Shown {α : Type} (Γ : Context α) (A : α → Board) (I : ∀ i, Finset (A i).X) :=
  Word Γ (fun i => (A i).code (I i))

abbrev Roster {α : Type} (Γ : Context α) (A : α → Board)
    (l : ∀ i, List (Finset (A i).X)) :=
  Archive.Visible Γ (fun i => (A i).code) l
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

