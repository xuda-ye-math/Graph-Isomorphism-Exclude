module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameRead
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Compute
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot

@[expose] public section

/-! # Address the first raw cell at any position, without searching for the unit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
variable (a : PointBoard)

def places : Tables.Subset.Domain a.X :=
  ⟨a.positions,a.D.positionOrder.distinct,a.D.positionOrder.complete⟩

abbrev Place := Fin (Fintype.card a.X)
abbrev siteAt (k : a.Place) : a.Site := k.cast (Ordered.length a.places).symm

theorem atIndex_onto (c : a.Cell) : ∃ j, a.atIndex j = c := by
  have hc : c ∈ a.cells :=
    List.mem_flatMap.mpr ⟨c.1,List.mem_finRange _,List.mem_map.mpr
      ⟨c.2,List.mem_finRange _,rfl⟩⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
  refine ⟨i.cast ((List.length_map _).symm.trans (congrArg List.length a.cells_eq)),?_⟩
  simpa only [atIndex,Fin.cast_cast,Fin.cast_refl,id_eq] using hi

theorem span_pos (k : a.Site) : 0 < a.span k := by
  obtain ⟨j,hj⟩ := a.fronts (a.positions.get k)
  have ht := a.D.positionOrder.distinct.get_inj_iff.mp hj
  rw [← ht]
  exact Nat.zero_lt_of_lt (a.atIndex j).2.isLt

def firstIndex (k : a.Place) : Fin a.points.length :=
  (a.atIndex_onto ⟨a.siteAt k,⟨0,a.span_pos _⟩⟩).choose

theorem first_spec (k : a.Place) :
    a.atIndex (a.firstIndex k) = ⟨a.siteAt k,⟨0,a.span_pos _⟩⟩ :=
  (a.atIndex_onto _).choose_spec

theorem first_iff (k : a.Place) (j : Fin a.points.length) :
    (a.atIndex j).1.val = k.val ∧ (a.atIndex j).2.val = 0 ↔ j.val = (a.firstIndex k).val := by
  rw [← Fin.ext_iff (a := j),← a.ordered.injective.eq_iff]
  change _ ↔ a.fullPoint (a.atIndex j) = a.fullPoint (a.atIndex (a.firstIndex k))
  rw [a.first_spec]
  constructor
  · rintro ⟨h,t⟩
    apply congrArg a.fullPoint
    have he {m n : ℕ} {u : Fin m} {v : Fin n} (e : m = n) (w : u.val = v.val) :
        HEq u v := by
      subst n
      exact heq_of_eq (Fin.ext w)
    have e : (a.atIndex j).1 = a.siteAt k := Fin.ext h
    exact Sigma.ext e (he (congrArg a.span e) t)
  · intro e
    have eq : a.ordered j = a.ordered (a.firstIndex k) := by
      change _ = a.fullPoint (a.atIndex (a.firstIndex k))
      rwa [a.first_spec]
    rw [a.ordered.injective eq,a.first_spec]
    exact ⟨rfl,rfl⟩

theorem Lengths.places (h : Lengths Γ x) : Num Γ (fun i => Fintype.card (x i).X) :=
  h.count.congr fun i => Ordered.length (x i).places

theorem Lengths.first (h : Lengths Γ x) (k : ∀ i, (x i).Place)
    (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((x i).firstIndex (k i)).val) := by
  let n := fun i => (x i).points.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := (h.pull inc).locate Sigma.snd (Num.finIndex Γ n)
  apply Solvable.uniqueValue h.total (fun i => ((x i).firstIndex (k i)).isLt)
  exact (bit_and (bit_eq_num t.site (hk.liftFin n)) (bit_isZero t.row)).congr fun z =>
    congrArg bit (propext ((x z.1).first_iff (k z.1) z.2))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
