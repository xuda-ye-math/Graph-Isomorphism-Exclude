module

public import GIReduce.LogSquared.Tables.Diagram

@[expose] public section

/-!
# The lowest and highest orbit lists

Empty names identify no two rows. The full name set has only one
orbit. The lowest table is thus obtained by a computable relabeling
even when deduplication does not preserve the initial enumeration.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

def baseRow (a : (F.nodes ρ 0).Index) : Fin n :=
  Quotient.lift (fun z : Name k 0 × Fin n => z.2) (by
    rintro ⟨I,x⟩ ⟨J,y⟩ ⟨_,g,hg,he⟩
    change g ∈ F.part I.val at hg
    rw [Finset.card_eq_zero.mp I.property,F.empty,Subgroup.mem_bot] at hg
    subst g
    exact (ρ.act_one x).symm.trans he) ((F.nodes ρ 0).number.symm a)

theorem base_cell (I : Name k 0) (x : Fin n) :
    F.baseRow ρ ((F.nodes ρ 0).cell I x) = x := by
  rw [baseRow,Bundle.cell,Equiv.symm_apply_apply]
  rfl

def bottom : Layer (F.nodes ρ 0).tableAction ρ where
  parent := F.baseRow ρ
  covers x := ⟨_,F.base_cell ρ ⟨∅,Finset.card_empty⟩ x⟩
  respects := by
    intro a g
    obtain ⟨i,x,rfl⟩ := (F.nodes ρ 0).represent a
    rw [Bundle.move,F.base_cell,F.base_cell]

theorem bottom_rows (a : (F.nodes ρ 0).Index) :
    (F.nodes ρ 0).rows a = {(F.bottom ρ).parent a} := by
  change _ = {F.baseRow ρ a}
  obtain ⟨i,x,rfl⟩ := (F.nodes ρ 0).represent a
  rw [F.base_cell]
  ext y
  constructor
  · rintro ⟨j,h⟩
    exact (F.base_cell ρ j y).symm.trans
      ((congrArg (F.baseRow ρ) h).trans (F.base_cell ρ i x))
  intro h
  exact ⟨i,congrArg ((F.nodes ρ 0).cell i) (Set.mem_singleton_iff.mp h)⟩

def full : Name k k := ⟨Finset.univ,by rw [Finset.card_univ,Fintype.card_fin]⟩

theorem unique_full (I : Name k k) : I = full := by
  exact Subtype.ext (Finset.eq_univ_of_card _ (I.property.trans (Fintype.card_fin k).symm))

theorem top_count (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive) :
    (F.nodes ρ k).codes.length = 1 := by
  rw [← Fintype.card_fin (F.nodes ρ k).codes.length,Fintype.card_eq_one_iff]
  refine ⟨(F.nodes ρ k).cell full ⟨0,hn⟩,fun a => ?_⟩
  obtain ⟨i,x,rfl⟩ := (F.nodes ρ k).represent a
  rw [unique_full i,Bundle.cell_eq]
  obtain ⟨g,hg⟩ := ht x ⟨0,hn⟩
  exact ⟨rfl,g.val,g.property,hg⟩

end Parts
end Flags
end GI.LogSquared.Star
