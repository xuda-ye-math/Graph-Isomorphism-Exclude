module

public import GIMachine.First.Direct.Data
public import GIReduce.Table.Fixed.Joint.Stabilizer

@[expose] public section

/-!
# The distinguished row of the single parent

The roster of the unique parent lists every point in the input order.
Consequently the origin of its child action has row number zero.
-/

namespace GI.RAM.First.Direct

open Formula GI.Tables GI.Tables.Fixed.Joint

namespace Extension

variable {d s : ℕ} {H : Type} [Group H] (u : Section d s H)

theorem only (h : u.orbits.count = 1) (b : Fin u.orbits.count) : b = u.a := by
  apply Fin.ext
  omega

theorem row_eq (h : u.orbits.count = 1) : u.row.val = 0 :=
  congrArg Fin.val (rows_eq u.orbits.layer u.a (only u h) u.origin).symm

end Extension

theorem row {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    {u : ∀ i, Section (d i) (s i) (H i)} (h : Given Γ u) :
    Num Γ (fun i => (u i).row.val) :=
  (Num.const Γ 0).congr (fun i => (Extension.row_eq (u i) (h.single i)).symm)

end GI.RAM.First.Direct
