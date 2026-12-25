module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Catalogue
public import GIMachine.Quartic.Solvable.Cut.Result
public import GIMachine.Quartic.Solvable.Family.Result
public import GIMachine.Quartic.Solvable.Selection.Central
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Preparing recursive requests

A cut computes its quotient request first. A batch computes the
ordered transversal and starts with an empty response prefix.
Narrowing retains the original width target on successive quotients.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Formula Image Derivation GI.RAM.Quartic.Aligned.Common

section

variable (X : Job)

def beginBatch (s : List X.N.G) (cap : ℕ) (header : Bits) :=
  scan X s (Branch.reps X.toFrame s cap) header (fun _ => none) 0

def select : X.N.Decision → Bits
  | .cut C => split X C 1 (main (X.quotient C))
  | .commuting s _ _ => beginBatch X s (X.N.dimension^29) (Codec.nat.put 2)
  | .blocks s m _ _ B =>
    beginBatch X s (m^14) (narrowHeader (X.toFrame.restrict s) (X.N.dimension/m) B)

def simple : X.N.SimpleChoice → Bits
  | .base _ => scalar X
  | .cut C => split X C 2 (abelian (X.quotient C))

def narrowBody (k : ℕ) (B : X.N.Family k) :=
  Codec.nat.put k ++ (Driver.frame (Family.packet X.toFrame B) ++ X.packet)

theorem narrow_eq (k : ℕ) (B : X.N.Family k) : narrow X k B = tag 3 (narrowBody X k B) := by
  simp only [narrow,narrowHeader,tag,narrowBody,List.append_assoc]

def reduce (k : ℕ) (B : X.N.Family k) :=
  if h : X.N.dimension ≤ k then main X else
    let C := B.cut (Nat.lt_of_not_ge h)
    split X C 1 (narrow (X.quotient C) k (B.upper C))

end

variable {α : Type} {Γ : Context α} {X : α → Job} (h : Input Γ X)

include h

theorem split_word (C : ∀ a, (X a).N.Cut)
    (hc : Word Γ (fun a => (X a).rows (C a).rows)) (j : ℕ) {high : α → Bits}
    (hu : Word Γ high) :
    Word Γ (fun a => split (X a) (C a) j (high a)) :=
  (Num.const Γ 5).put.append ((Fields.frame_word hu).append
    ((Num.const _ j).put.append ((Fields.frame_word h.packet).append hc)))

theorem header_word (k : α → ℕ) (B : ∀ a, (X a).N.Family (k a))
    (hk : Num Γ k) (hb : Word Γ (fun a => Family.packet (X a).toFrame (B a))) :
    Word Γ (fun a => narrow (X a) (k a) (B a)) :=
  ((Num.const Γ 3).put.append (hk.put.append (Fields.frame_word hb))).append h.packet

theorem begin_word (s : ∀ a, List (X a).N.G)
    (hs : PermList Γ (fun a => (s a).map (X a).act))
    (cap : α → ℕ) (hc : Num Γ cap) (hi : ∀ a, (listGroup (s a)).index ≤ cap a)
    {header : α → Bits} (hh : Word Γ header) :
    Word Γ (fun a => beginBatch (X a) (s a) (cap a) (header a)) := by
  have hw := Branch.representatives (s := s) h.toData hs hc hi
  apply ((Num.const Γ 7).put.append ((Fields.frame_word h.packet).append
    ((Fields.frame_word hs).append ((Fields.frame_word hw).append
      ((Fields.frame_word hh).append ((Num.const _ 0).put.append (Word.const Γ []))))))).congr
  intro a
  rfl

theorem reduce_word (k : α → ℕ) (B : ∀ a, (X a).N.Family (k a))
    (hk : Num Γ k) (hb : Word Γ (fun a => Family.packet (X a).toFrame (B a))) :
    Word Γ (fun a => reduce (X a) (k a) (B a)) := by
  have ht : Num Γ (fun a => bit ((X a).N.dimension ≤ k a)) := by
    apply (h.toData.dimension.iteLe hk (Num.const _ 1) (Num.const _ 0)).congr
    intro a
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply cases_word ht
  · apply (((Num.const Γ 1).put.append h.packet).reindex Subtype.val).congr
    intro a
    rw [reduce,dite_eq_left a.property]
    rfl
  · let e := @Subtype.val α (fun a => ¬(X a).N.dimension ≤ k a)
    let l := fun a : {a // ¬(X a).N.dimension ≤ k a} => Nat.lt_of_not_ge a.property
    let C := fun a => (B (e a)).cut (l a)
    have r := h.reindex e
    have hc := Family.cut r.toData (k := k ∘ e) (fun a => B (e a)) (hb.reindex e) l
    have hu := Family.upper r.toData (k := k ∘ e) (fun a => B (e a)) (hb.reindex e) C hc
    have hw := header_word (r.quotient C hc) (k ∘ e)
      (fun a => (B (e a)).upper (C a)) (hk.reindex e) hu
    apply (split_word r C hc 1 hw).congr
    intro a
    rw [reduce,dite_eq_right a.property]
    rfl

end GI.RAM.First.Quartic.Inflation.Solvable.Control
