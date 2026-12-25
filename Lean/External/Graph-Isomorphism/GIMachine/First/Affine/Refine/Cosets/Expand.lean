module

public import GIMachine.First.Affine.Refine.Cosets.Prune

@[expose] public section

/-!
# Breadth-first multiplication on visible representatives

One round appends the right products by every generator and its inverse.
The upper list is kept in its given order. The next pass then removes
duplicate cosets and discards overflow.
-/

namespace GI.RAM.First.Affine.Refine.Cosets

open Formula GI.Tables.Fixed Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {gs ys : (a : α) → List (Perm (n a))} {g : (a : α) → Perm (n a)}

theorem products (h : PermList Γ ys) (hg : Scan.Table Γ g) (hn : Num Γ n) :
    PermList Γ (fun a => (ys a).map (g a * ·)) := by
  let m := fun a => (ys a).length
  exact h.map (f := fun a y => g a * y)
    ((hg.liftFin m).mul (h.entries hn) (hn.liftFin m))

theorem expand (h : PermList Γ ys) (hs : PermList Γ gs) (hn : Num Γ n) :
    PermList Γ (fun a => Sift.expand (gs a) (ys a)) := by
  let m := fun a => (ys a).length
  have letters := hs.letters hn
  exact h.append (h.cross letters (f := fun _ u v => u*v)
    (products (letters.liftFin m) (h.entries hn) (hn.liftFin m)))

variable {D K : α → ℕ} {X : (a : α) → ImageTask (D a) (K a)}
    {L U : (a : α) → Node (X a)}
    {xs : (a : α) → List (X a).P}

theorem expanded (h : Image.Data Γ X) (hu : Given Γ X U) (hl : Visible Γ X xs) :
    Visible Γ X (fun a => Sift.expand (U a).gens (xs a)) := by
  apply Word.congr (expand hl hu h.size)
  intro a
  simp only [Sift.expand,Sift.letters,List.map_append,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,map_inv,map_mul]

def trim {H : Type} (cap : ℕ) (l : List H) := if l.length ≤ cap then l else []

theorem trimmed (hc : Num Γ n) (hl : Visible Γ X xs) :
    Visible Γ X (fun a => trim (n a) (xs a)) := by
  apply Word.congr (Word.iteLe (Image.Data.count hl) hc hl
    (PermList.empty (fun a => (X a).b)))
  intro a
  dsimp only
  rw [trim]
  split <;> rfl

theorem advance (h : Image.Data Γ X) (hb : Given Γ X L) (hu : Given Γ X U)
    (hl : Visible Γ X xs) (hc : Num Γ n) :
    Visible Γ X (fun a => trim (n a) (prune (L a) (Sift.expand (U a).gens (xs a)))) :=
  trimmed hc (pruned h hb (expanded h hu hl))

end GI.RAM.First.Affine.Refine.Cosets
