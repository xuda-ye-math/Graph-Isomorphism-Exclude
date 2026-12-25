module

public import Isomorphism.First.Alternative.Short.Diagonal.Columns
public import Isomorphism.First.Alternative.Short.Pullback.Restored

@[expose] public section

/-!
# Synchronized and independent actions on the square

A generator pair acts on two consecutive copies of a single domain. For
a synchronized list the positions in both projections must agree. For a
product the original lists are kept in order with the opposite column
filled by identity permutations.
-/

namespace GI.RAM.ShortRead.Diagonal

open Formula First GI.Faithful First.Image

variable {α : Type} {Γ : Context α} {m : α → ℕ}
    {G X : α → Type} [∀ a, Group (G a)]
    (u : ∀ a, G a →* Perm (m a)) (hm : Num Γ m)

include hm

theorem synchronized (xs : ∀ a, List (X a)) (f g : ∀ a, X a → G a)
    (hf : PermList Γ (fun a => (xs a).map fun x => u a (f a x)))
    (hg : PermList Γ (fun a => (xs a).map fun x => u a (g a x))) :
    PermList Γ (fun a => (xs a).map fun x => Wreath.square (u a) (f a x, g a x)) := by
  let k := fun a => (xs a).length
  have p := mapped (l := xs) (f := fun a x => u a (f a x)) hm hf
  have q := mapped (l := xs) (f := fun a x => u a (g a x)) hm hg
  exact Atom.Probe.mapTables (l := xs) (n := fun a => m a + m a)
    (fun a x => Wreath.square (u a) (f a x, g a x))
    (hf.count.congr fun _ => List.length_map _)
    (block_table (hm.liftFin k) (hm.liftFin k) p q)

theorem product (xs ys : ∀ a, List (G a))
    (hx : PermList Γ (fun a => (xs a).map (u a)))
    (hy : PermList Γ (fun a => (ys a).map (u a))) :
    PermList Γ (fun a => (productGenerators (xs a) (ys a)).map (Wreath.square (u a))) := by
  let k := fun a => (xs a).length
  let l := fun a => (ys a).length
  have p := mapped (l := xs) (f := fun a => u a) hm hx
  have q := mapped (l := ys) (f := fun a => u a) hm hy
  have h₁ := Atom.Probe.mapTables (l := xs) (n := fun a => m a + m a)
    (fun a x => Lift.block (m a) (m a) (u a x, 1))
    (hx.count.congr fun _ => List.length_map _)
    (block_table (hm.liftFin k) (hm.liftFin k) p (Scan.Table.identity (hm.liftFin k)))
  have h₂ := Atom.Probe.mapTables (l := ys) (n := fun a => m a + m a)
    (fun a y => Lift.block (m a) (m a) (1, u a y))
    (hy.count.congr fun _ => List.length_map _)
    (block_table (hm.liftFin l) (hm.liftFin l) (Scan.Table.identity (hm.liftFin l)) q)
  apply Word.congr (h₁.append h₂)
  intro a
  change _ = (Codec.permutation (m a + m a)).list.put
    ((productGenerators (xs a) (ys a)).map (Wreath.square (u a)))
  rw [productGenerators, List.map_append, List.map_map, List.map_map]
  change _ = (Codec.permutation _).list.put
    (((xs a).map fun x => Lift.block (m a) (m a) (u a x, u a 1)) ++
      (ys a).map fun y => Lift.block (m a) (m a) (u a 1, u a y))
  rw [map_one]

end GI.RAM.ShortRead.Diagonal
