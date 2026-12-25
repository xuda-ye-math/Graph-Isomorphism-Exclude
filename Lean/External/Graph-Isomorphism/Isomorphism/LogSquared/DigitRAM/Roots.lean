module

public import Isomorphism.LogSquared.DigitRAM.Powers

@[expose] public section

/-! # One lifted representative for each point of a prime layer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Basis
variable {d : ℕ} (J : TopBase d) (m p : ℕ)

local instance equality : DecidableEq (layer J m p) :=
  letI : DecidableEq (J.powerCover (m*p)).denote := (J.level (m*p)).eqDenote
  inferInstance

abbrev action := (Numbering.regular (layer J m p)).comap (project J m p)
abbrev roots := Sift.stages (action J m p) 1 (lift J m) p
abbrev width := (Cyclic.entries J m p).dedup.length

theorem roots_map : (roots J m p).map (project J m p) = Cyclic.entries J m p := by
  rw [roots,action,Sift.stages_map,lift_map]
  rfl

theorem unique : (Cyclic.entries J m p).dedup = Cyclic.entries J m p :=
  (Numbering.distinct _ _).dedup

theorem length : (roots J m p).length = width J m p := by
  rw [width,unique,← roots_map,List.length_map]

variable (hp : p.Prime)

abbrev rank := Rows.rank (Cyclic.entries J m p) (Cyclic.complete J m p hp)

include hp in
theorem small : (roots J m p).length ≤ p := by
  rw [length,← Nat.card_fin (width J m p),← Nat.card_congr (rank J m p hp)]
  exact Nat.le_of_dvd hp.pos (Cyclic.divides J m p)

abbrev get (i : Fin (width J m p)) := (roots J m p).get (i.cast (length J m p).symm)

private theorem at_eq {β : Type} {x y : List β} (e : x = y) (i : ℕ)
    {h : i < x.length} {k : i < y.length} : x[i] = y[i] := by subst y; rfl

theorem get_project (i : Fin (width J m p)) :
    project J m p (get J m p i) = (rank J m p hp).symm i := by
  change (project J m p) ((roots J m p)[i.val]'(by rw [length]; exact i.isLt)) =
    (Cyclic.entries J m p).dedup[i.val]
  have h : ((roots J m p).map (project J m p))[i.val]'(by
      rw [List.length_map,length]; exact i.isLt) = (Cyclic.entries J m p).dedup[i.val] := by
    exact at_eq ((roots_map J m p).trans (unique J m p).symm) i.val
  simpa only [List.getElem_map] using h

theorem first : (rank J m p hp 1).val = 0 := by
  change (Cyclic.entries J m p).dedup.idxOf 1 = 0
  rw [unique]
  obtain ⟨l,h⟩ := Sift.stages_head (Numbering.regular (layer J m p)) 1 (generators J m p) p
  rw [Cyclic.entries,Numbering.elements,h]
  simp

end Basis

end GI.LogSquared.DigitRAM
end
