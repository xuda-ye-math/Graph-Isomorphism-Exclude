module

public import Isomorphism.LogSquared.CircuitRAM.Levels

@[expose] public section

/-! # Charging every prefix sift in either output order -/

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
    (xs : ∀ a, List (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))

theorem tables {n k : α → ℕ} (f : ∀ a, Fin (k a) → Perm (n a)) (hk : Num Γ k)
    (h : Scan.Table (Γ.bindFin k) (fun z => f z.1 z.2)) :
    PermList Γ (fun a => (List.finRange (k a)).map (f a)) := by
  apply PermList.build (hk.congr (fun a => by simp))
  apply (Word.tabulateFin hk (f := fun a i => (Codec.permutation (n a)).put (f a i)) h).congr
  intro a
  simp only [List.flatMap_def,List.finRange,List.map_ofFn]
  rfl

variable (g : ∀ a, (v a).G) (hg : Scan.Table Γ (fun a => (v a).act (g a)))

include hn hs hx hg

theorem residue_word (t : α → ℕ) (ht : Num Γ t) :
    Scan.Table Γ (fun a => (v a).act (Strip.part (v a) (s a) (xs a) (g a) (t a))) :=
  Strip.strip v s (fun a => (xs a).take (t a)) g hn hs (Pointwise.take_word v xs t hx ht) hg

theorem emit :
    PermList Γ (fun a => (walk (v a).D.ρ (xs a) (s a) (g a)).map (v a).act) := by
  let n := fun a => (xs a).length+1
  have m : Num Γ n := (Pointwise.count_num v xs hx).add (Num.const _ 1)
  have h := residue_word (fun z : Σ a, Fin (n a) => v z.1) (fun z => s z.1)
    (fun z => xs z.1) (hn.liftFin n) (hs.liftFin n) (hx.liftFin n)
    (fun z => g z.1) (hg.liftFin n) (fun z => z.2.val) (Num.finIndex _ _)
  apply Word.congr (tables (fun a i => (v a).act (residue (v a) (xs a) (s a) (g a) i)) m h)
  intro a
  simp only [← walk_eq,List.map_map,Function.comp_def]

theorem reversed :
    PermList Γ (fun a => (walk (v a).D.ρ (xs a) (s a) (g a)).reverse.map (v a).act) := by
  let n := fun a => (xs a).length+1
  have l := Pointwise.count_num v xs hx
  have m : Num Γ n := l.add (Num.const _ 1)
  have r : Num (Γ.bindFin n) (fun z => z.2.rev.val) :=
    ((l.liftFin n).sub (Num.finIndex _ _)).congr (fun z => by simp [Fin.rev,n])
  have h := residue_word (fun z : Σ a, Fin (n a) => v z.1) (fun z => s z.1)
    (fun z => xs z.1) (hn.liftFin n) (hs.liftFin n) (hx.liftFin n)
    (fun z => g z.1) (hg.liftFin n) _ r
  apply Word.congr (tables (fun a i => (v a).act (residue (v a) (xs a) (s a) (g a) i.rev)) m h)
  intro a
  simp only [← walk_eq,← List.map_reverse,List.finRange_reverse,List.map_map,
    Function.comp_def]

end Wire

end GI.LogSquared.StraightLine
end
