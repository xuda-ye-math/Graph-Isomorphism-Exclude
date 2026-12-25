module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Distinct

@[expose] public section

/-! # Addresses in a repeated list from its equality tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointTape

variable {X : α → Type} [∀ i, DecidableEq (X i)] {l : ∀ i, List (X i)}

theorem first_le {Y : Type} [DecidableEq Y] (s : List Y) (j : Fin s.length) :
    s.idxOf (s.get j) ≤ j.val := by
  induction s with
  | nil => exact Fin.elim0 j
  | cons a s ih =>
    cases j using Fin.cases with
    | zero => simp
    | succ k =>
      change (a :: s).idxOf (s.get k) ≤ k.val+1
      rw [List.idxOf_cons]
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih k)

/-- The first offset is used as a key. The order in the deduplicated
list is still determined by the last occurrence of each value. -/
def key {Y : Type} [DecidableEq Y] (s : List Y) (x : Y) :=
  Codec.nat.put (s.idxOf x) ++ []

def raw (Γ : Formula.Context α) (l : ∀ i, List (X i)) :=
  Num ((Γ.bindFin fun i => (l i).length).bindFin fun z => (l z.1).length)
    (fun z => bit ((l z.1.1).get z.1.2 = (l z.1.1).get z.2))

theorem keys (h : Num Γ (fun i => (l i).length)) (e : raw Γ l) :
    Archive.Visible Γ (fun i => key (l i)) (fun i => (l i).dedup) := by
  apply Archive.Visible.dedup (l := l) _ e
  apply Archive.visible h
  let n := fun i => (l i).length
  let j := fun z : Σ i, Fin (n i) =>
    (⟨_,List.idxOf_lt_length_of_mem ((l z.1).get_mem z.2)⟩ : Fin (n z.1))
  have f := firstFin (h.liftFin n) (p := fun (z : Σ i, Fin (n i)) (k : Fin (n z.1)) => (l z.1).get z.2 = (l z.1).get k)
    e j (fun z => (List.idxOf_get (j z).isLt).symm) (by
      intro z k hk he
      change k.val < (l z.1).idxOf ((l z.1).get z.2) at hk
      rw [he] at hk
      exact hk.not_ge (first_le _ k))
  exact f.put.append (Word.const _ [])

end PointTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
