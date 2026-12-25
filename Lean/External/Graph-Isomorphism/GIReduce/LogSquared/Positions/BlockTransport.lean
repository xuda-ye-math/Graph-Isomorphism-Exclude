module

public import GIReduce.LogSquared.Positions.BlockScan

@[expose] public section

/-!
# One actual transporter per center identification
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
variable (D : Centers F H I) (i j : I)
variable [DecidableEq I] [DecidableEq (Iso D i j)] (s : List H)

def transporter (a : Iso D i j) :=
  (s.find? (fun g => decide (readArrow D i j g = some a))).getD 1

theorem transporter_read (a : Iso D i j) (ha : a ∈ choices D i j s) :
    readArrow D i j (transporter D i j s a) = some a := by
  unfold transporter
  cases he : s.find? (fun g => decide (readArrow D i j g = some a)) with
  | none =>
    obtain ⟨g,hg,h⟩ := (choices_iff D i j s a).mp ha
    exact False.elim (List.find?_eq_none.mp he g hg (decide_eq_true ((read_eq _ _ _ _ _).mpr h)))
  | some g =>
    have hv := List.find?_some he
    exact of_decide_eq_true hv

def reps := (choices D i j s).map (transporter D i j s)

theorem reps_bound {b : ℕ} (hb : Periods H b) : (reps D i j s).length ≤ b := by
  rw [reps,List.length_map]
  exact choices_bound _ _ _ _ hb

theorem rep_hits (g : H) (hg : g ∈ reps D i j s) : D.W.act i g = j := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ((read_eq _ _ _ _ _).mp (transporter_read _ _ _ _ _ ha)).choose

theorem rep_covers (hs : ∀ g, g ∈ s) (g : H) (hg : D.W.act i g = j) :
    ∃ t ∈ reps D i j s, readArrow D i j t = readArrow D i j g := by
  let a := D.arrow i j g hg
  have ha := (choices_spec D i j s hs a).mpr ⟨g,hg,rfl⟩
  exact ⟨_,List.mem_map_of_mem ha,(transporter_read D i j s a ha).trans
    ((read_eq D i j g a).mpr ⟨hg,rfl⟩).symm⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

