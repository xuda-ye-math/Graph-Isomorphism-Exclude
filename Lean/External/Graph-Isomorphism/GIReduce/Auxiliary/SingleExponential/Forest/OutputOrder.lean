module

public import GIReduce.Auxiliary.SingleExponential.Forest.Order

@[expose] public section

/-!
# Ordered output of a finished comparison

Take every narrow piece once, in input mask order. For the three
larger parts, use the first pair of disjoint unions of whole pieces
whose sizes are between a quarter and a third. The remaining letters
form the third part.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Output

open Recursion
open scoped Classical

variable {q : Instance} {x : Frame history q} (P : Pieces (group x))

def Good (d : Finset q.X) :=
  P.Whole d ∧ q.degree ≤ 4 * d.card ∧ 3 * d.card ≤ q.degree

def Fits (p : Finset q.X × Finset q.X) :=
  Good P p.1 ∧ Good P p.2 ∧ Disjoint p.1 p.2

def candidates :=
  ((allMasks q) ×ˢ (allMasks q)).filter (fun p => decide (Fits P p))

theorem nonempty : candidates P ≠ [] := by
  obtain ⟨d,e,hd,he,ha,h₁,h₂,h₃,h₄⟩ := P.balanced
  apply List.ne_nil_of_mem (a := (d,e))
  exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨mem_allMasks _ _,mem_allMasks _ _⟩,
    decide_eq_true (show Fits P (d,e) from ⟨⟨hd,h₁,h₂⟩,⟨he,h₃,h₄⟩,ha⟩)⟩

def pair := (candidates P).head (nonempty P)

theorem fits : Fits P (pair P) := of_decide_eq_true (List.mem_filter.mp (List.head_mem (nonempty P))).2

variable (hs : Series (group x)) (hp : 0 < q.degree)

def narrow : Display x (Fin (Order.list q P.sets).length) :=
  ⟨P.ordered (Order.order q P.sets),hs⟩

def three : Display x (Fin 3) :=
  let h := fits P
  ⟨Domains.three _ _ hp (P.whole_independent h.1.1) (P.whole_independent h.2.1.1) h.2.2
    h.1.2.1 h.1.2.2 h.2.1.2.1 h.2.1.2.2,hs⟩

theorem bounds (i : Fin 3) :
    q.degree ≤ 4 * (three P hs hp).parts.n i ∧ 2 * (three P hs hp).parts.n i ≤ q.degree :=
  let h := fits P
  Domains.three_size _ _ h.1.2.1 h.1.2.2 h.2.1.2.1 h.2.1.2.2 h.2.2 i

def display : Displayed x :=
  .product hp _ (narrow P hs) (fun i => P.small _ (Order.order q P.sets i).property)
    (three P hs hp) (fun i => (bounds P hs hp i).1) (fun i => (bounds P hs hp i).2)

variable (h : (tree x).Finished (group x)) (hn : group x ≠ ⊥)

def pieces := h.crown.packet hn h.small (h.crown.independent h.thin h.full)

include h hn in
theorem positive : 0 < q.degree :=
  lt_of_lt_of_le (by decide : 0 < 12) (h.crown.degree_floor hn h.small)

def result : Displayed x :=
  display (pieces h hn) (h.crown.reduced.series h.crown.valid) (positive h hn)

end GI.Auxiliary.SingleExponential.Forest.Output
