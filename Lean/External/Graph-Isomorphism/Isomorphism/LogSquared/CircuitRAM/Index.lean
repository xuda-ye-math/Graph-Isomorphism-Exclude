module

public import Isomorphism.LogSquared.CircuitRAM.Breadth

@[expose] public section

/-! # Collecting bounded slices of a derivation without reordering the registers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.Faithful (Perm)
namespace Wire

variable {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)

variable {m : α → ℕ}

theorem range_eq (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp

theorem gather (f : ∀ a, Fin (m a) → List (v a).G) (hm : Num Γ m)
    (hf : PermList (Γ.bindFin m) (fun z => (f z.1 z.2).map (v z.1).act)) :
    PermList Γ (fun a => ((List.finRange (m a)).flatMap (f a)).map (v a).act) := by
  apply Word.congr (Strong.collectFin (fun a j => (f a j).map (v a).act) hm hf)
  intro a
  simp only [List.map_flatMap]

theorem times (f : ∀ a, ℕ → List (v a).G) (hm : Num Γ m)
    (hf : PermList (Γ.bindFin m) (fun z => (f z.1 z.2.val).map (v z.1).act)) :
    PermList Γ (fun a => ((List.range (m a)).flatMap (f a)).map (v a).act) := by
  apply Word.congr (gather v (fun a i => f a i.val) hm hf)
  intro a
  simp only [range_eq,List.flatMap_map]

theorem rowsAt (xs : ∀ a, List (v a).X)
    (f : ∀ a, Fin (xs a).length → List (v a).G)
    (hm : Num Γ (fun a => (xs a).length))
    (hf : PermList (Γ.bindFin fun a => (xs a).length)
      (fun z => (f z.1 z.2).map (v z.1).act))
    (eq : ∀ a, (List.finRange (xs a).length).flatMap (f a) = s a) :
    PermList Γ (fun a => (s a).map (v a).act) :=
  Word.congr (gather v f hm hf) fun a =>
    congrArg (Codec.permutation _).list.put (congrArg (List.map (v a).act) (eq a))

end Wire

end GI.LogSquared.StraightLine
end
