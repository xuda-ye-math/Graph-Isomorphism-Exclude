module

public import Isomorphism.LogSquared.QuotientRAM.Permutation

@[expose] public section

/-! # Writing the generator maps along a factor permutation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.Quartic.Aligned.Common

namespace Piece

variable {c} (P : Piece c)

def translated (g : c.group) := P.blocks.map (fun s => P.row s g)

def actionInput (g : c.group) :=
  (Codec.permutation m).put (c.group.subtype g) ++ P.request

def actionOutput (g : c.group) :=
  P.answer P.blocks ++ ((Codec.permutation P.representatives.length).put
    (P.movement.actEquiv g) ++ P.answer (P.translated g))

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (h : Given p Γ)

include h

theorem conjugate (l : ∀ i, List (p i).group)
    (hl : PermList Γ (fun i => (l i).map (p i).action))
    (g : ∀ i, (z i).group) (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    PermList Γ (fun i => ((p i).row (l i) (g i)).map (p i).action) := by
  apply Word.congr (hl.conjugates (hg.inv h.cover.degree) h.cover.degree)
  intro i
  exact congrArg (Codec.permutation (n i)).list.put ((p i).permuted (l i) (g i)).symm

theorem block_list (j : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((p i).block (j i)).map (p i).action) :=
  conjugate p h (fun i => (p i).seedList) (seed_and_orbit p h).2.1
    (fun i => (p i).pos (j i)) (position p h j hj)

theorem translated_word (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    Word Γ (fun i => (p i).answer ((p i).translated (g i))) := by
  let k := fun i => (p i).representatives.length
  let q := fun w : Σ i, Fin (k i) => p w.1
  let f := fun i (j : Fin (k i)) => (p i).label ((p i).row ((p i).block j) (g i))
  have hs := liftFin p h k
  have rows := block_list q hs (fun w => w.2) (Num.finIndex Γ k)
  have all := conjugate q hs (fun w => (q w).block w.2) rows (fun w => g w.1) (hg.liftFin k)
  have count := bound p h
  apply Word.congr (count.put.append (Fields.tabulate (f := f) count all))
  intro i
  simp only [answer,translated,blocks,List.length_map,List.map_map]
  have he : f i = ((p i).label ∘ ((fun s => (p i).row s (g i)) ∘ (p i).row (p i).seedList))
    ∘ (p i).representatives.get := rfl
  rw [he,← List.map_ofFn,List.ofFn_get]

theorem action_word (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    Word Γ (fun i => (p i).actionOutput (g i)) :=
  (visible p h).append (Word.append (permutation p h g hg) (translated_word p h g hg))

end Piece

end GI.LogSquared.QuotientChief
end
