module

public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Commutators and conjugates on visible generators

All list constructions use the original nested order. The formula for
a pass of normal closure forms both orientations of the ambient letters.
-/

namespace GI.RAM.First.Image.PermList

open Formula
open scoped commutatorElement
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {xs ys : (a : α) → List (Perm (n a))} {g : (a : α) → Perm (n a)}

theorem letters (h : PermList Γ xs) (hn : Num Γ n) :
    PermList Γ (fun a => Sift.letters (xs a)) := by
  have inv := h.map (f := fun _ x => x⁻¹)
    ((h.entries hn).inv (hn.liftFin (fun a => (xs a).length)))
  exact h.append inv

theorem cross (h : PermList Γ xs) (hy : PermList Γ ys)
    {f : (a : α) → Perm (n a) → Perm (n a) → Perm (n a)}
    (hf : PermList (Γ.bindFin fun a => (xs a).length)
      (fun z => (ys z.1).map (f z.1 ((xs z.1).get z.2)))) :
    PermList Γ (fun a => (xs a).flatMap (fun u => (ys a).map (f a u))) := by
  apply build ((h.count.mul hy.count).congr (fun a => by simp [List.length_flatMap]))
  apply (Restrict.flatMap_word (l := xs)
    (f := fun a u => ((ys a).map (f a u)).flatMap (Codec.permutation (n a)).put)
    h.count hf.data).congr
  intro a
  rw [List.flatMap_assoc]

theorem brackets (h : PermList Γ ys) (hg : Scan.Table Γ g) (hn : Num Γ n) :
    PermList Γ (fun a => (ys a).map (fun y => ⁅g a, y⁆)) := by
  let k := fun a => (ys a).length
  have x := hg.liftFin k
  have y := h.entries hn
  have m := hn.liftFin k
  apply h.map (f := fun a z => ⁅g a, z⁆)
  simp only [commutatorElement_def]
  exact (((x.mul y m).mul (x.inv m) m).mul (y.inv m) m)

theorem commutators (h : PermList Γ xs) (hy : PermList Γ ys) (hn : Num Γ n) :
    PermList Γ (fun a => NormalList.commutators (xs a) (ys a)) := by
  let k := fun a => (xs a).length
  exact h.cross hy (f := fun _ x y => ⁅x,y⁆)
    ((hy.liftFin k).brackets (h.entries hn) (hn.liftFin k))

theorem conjugates (h : PermList Γ ys) (hg : Scan.Table Γ g) (hn : Num Γ n) :
    PermList Γ (fun a => (ys a).map (fun y => g a * y * (g a)⁻¹)) := by
  let k := fun a => (ys a).length
  have x := hg.liftFin k
  have y := h.entries hn
  have m := hn.liftFin k
  exact h.map (f := fun a y => g a * y * (g a)⁻¹) ((x.mul y m).mul (x.inv m) m)

theorem expand (h : PermList Γ xs) (hy : PermList Γ ys) (hn : Num Γ n) :
    PermList Γ (fun a => NormalList.expand (xs a) (ys a)) := by
  have letters := h.letters hn
  let k := fun a => (Sift.letters (xs a)).length
  exact hy.append (letters.cross hy (f := fun _ x y => x*y*x⁻¹)
    ((hy.liftFin k).conjugates (letters.entries hn) (hn.liftFin k)))

end GI.RAM.First.Image.PermList
