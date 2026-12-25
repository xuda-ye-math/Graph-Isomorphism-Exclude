module

public import GIMachine.First.Factor.Pairs
public import GIMachine.First.Factor.Rosters
public import GIMachine.First.Atom.Pointwise.Fast
public import GIMachine.First.Atom.Recover

@[expose] public section

/-!
# The ordered kernel and lifts as formulas over paired columns
-/

namespace GI.RAM.First.Factor

open Formula GI.Tables Atom
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {s b : α → ℕ}
    {xs : ∀ a, Columns (s a) (b a)} {ys : ∀ a, List (Perm (b a))}
    {y : ∀ a, Perm (b a)}

theorem kernel_word (hs : Num Γ s) (hb : Num Γ b) (hx : Packed Γ xs) :
    Packed Γ (fun a => kernel (xs a)) :=
  Pointwise.fastPointwise (fun a => view (s a) (b a)) xs (fun a => initial (s a) (b a))
    (fun a => rest (s a) (b a)) (hs.add hb) hx (initial_word hs hb) (rest_word b hs)

theorem lift_word (hs : Num Γ s) (hb : Num Γ b) (hx : Packed Γ xs) (hy : Scan.Table Γ y) :
    Scan.Table Γ (fun a => encodeColumn (s a) (b a) (lift (xs a) (y a))) := by
  have one : Scan.Record Γ (fun a => ((1 : Perm (s a)),y a)) := ⟨Scan.Table.identity hs,hy⟩
  exact Recover.recover (fun a => view (s a) (b a)) xs (fun a => initial (s a) (b a))
    (fun a => rest (s a) (b a)) (fun a => (1,y a)) (hs.add hb) hx
    (initial_word hs hb) (rest_word b hs) (pack hs hb one)

end GI.RAM.First.Factor
