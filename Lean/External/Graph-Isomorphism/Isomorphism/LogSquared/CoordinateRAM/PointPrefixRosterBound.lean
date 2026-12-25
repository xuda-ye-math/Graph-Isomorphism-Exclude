module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRosterStep

@[expose] public section

/-! # Account for every occurrence and both length markers in the frame tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

def halfBudget (n k : ℕ) := n+1+n*k
def stampBudget (n s t : ℕ) := halfBudget n s + halfBudget n t
def rosterBudget (n s t b : ℕ) :=
  let m := stampBudget n s t
  b+1 + b*(m+1+m)

section
variable {U W : Type} (u : CoverTable U) (w : CoverTable W) (n : ℕ)

theorem half_length (l : List U) (hl : l.length ≤ n) :
    (Codec.nat.list.put (l.map (rank u))).length ≤ halfBudget n u.rows.length := by
  apply (Codec.nat.list_length_le _ u.rows.length ?_).trans
  · rw [List.length_map]
    exact Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl)
  intro t ht
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
  rw [Codec.nat_length]
  classical
  exact List.idxOf_lt_length_of_mem (u.all y)

theorem stamp_length (p : List U × List W) (hp : p.1.length + p.2.length ≤ n) :
    (stamp u w p).length ≤ stampBudget n u.rows.length w.rows.length := by
  change (Codec.nat.list.put (p.1.map (rank u)) ++ Codec.nat.list.put (p.2.map (rank w))).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (half_length u n p.1 (by omega)) (half_length w n p.2 (by omega))

theorem roster_length (b d : ℕ) (hd : d ≤ n)
    (hb : (Pairs.scan u.rows w.rows d).length ≤ b) :
    (book (Pairs.scan u.rows w.rows d) (stamp u w)).length ≤
      rosterBudget n u.rows.length w.rows.length b := by
  let m := stampBudget n u.rows.length w.rows.length
  simp only [book,List.map_id_fun,id_eq,Replay.receipts,List.length_append,Codec.nat_length,
    List.length_map,List.flatMap_map]
  apply Nat.add_le_add (Nat.add_le_add_right hb 1)
  refine (Query.flatMap_length_le _ _ (m+1+m) ?_).trans (Nat.mul_le_mul_right _ hb)
  intro p hp
  have k := stamp_length u w n p (((Pairs.complete u.rows w.rows u.all w.all d p).mp hp).trans hd)
  simp only [Replay.wrap,List.length_append,Codec.nat_length]
  exact Nat.add_le_add (Nat.add_le_add_right k _) k
end

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
