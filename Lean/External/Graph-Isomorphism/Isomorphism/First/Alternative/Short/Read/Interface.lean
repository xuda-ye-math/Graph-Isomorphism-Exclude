module

public import GIReduce.Bound.Intersection.ShortEncoding
public import GIMachine.First.Image.Lists
public import GIMachine.First.Scan.Permutations

@[expose] public section

/-!
# Visible components of a short intersection packet

The base of a wreath row is indexed by the blocks. Generator entries
have a second index, independent of the number of blocks. These formulas
preserve the order in both lists and keep the representatives separate.
-/

namespace GI.RAM.ShortRead

open Formula

variable {α : Type}

structure Row (Γ : Context α) {s q : α → ℕ}
    (r : ∀ a, Faithful.Row (s a) (q a)) : Prop where
  outer : First.Scan.Table Γ (fun a => (r a).2)
  base : First.Scan.Table (Γ.bindFin q) (fun z => (r z.1).1 z.2)

structure Rows (Γ : Context α) {s q : α → ℕ}
    (r : ∀ a, Faithful.Rows (s a) (q a)) : Prop where
  count : Num Γ (fun a => (r a).1.length)
  entries : Row (Γ.bindFin (fun a => (r a).1.length)) (fun z => (r z.1).1.get z.2)
  rep : Row Γ (fun a => (r a).2)

structure Packet (Γ : Context α) (p : α → Faithful.Packet) : Prop where
  degree : Num Γ (fun a => (p a).degree)
  blocks : Num Γ (fun a => (p a).blocks)
  gens : First.Image.PermList Γ (fun a => (p a).groups.1)
  rels : First.Image.PermList Γ (fun a => (p a).groups.2.1)
  lifts : First.Image.PermList Γ (fun a => (p a).groups.2.2)
  left : Rows Γ (fun a => (p a).cosets.1)
  right : Rows Γ (fun a => (p a).cosets.2)

end GI.RAM.ShortRead
