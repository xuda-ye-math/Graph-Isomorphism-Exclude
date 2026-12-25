module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Capacity
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Enumerate
public import GIReduce.Auxiliary.SingleExponential.Replay.Tree

@[expose] public section

/-!
# Canonical bitmaps of the retained forest

Sort nodes by the binary mask in the original letter order. A temporary
enumeration of all masks is affordable at one inspection. The transmitted
packet contains only the actual nodes of the laminar tree.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open GI.Position.Equalizer First.Quartic.LabelScheme

abbrev board (q : Instance) : Cover.Board where
  X := q.X
  d := q.D.letters

variable (q : Instance) (T : Forest.Tree q.X)

export GI.Auxiliary.SingleExponential.Recursion.TreeOrder (nodes nodup member recover count)

def encode := Replay.receipts ((nodes q T).map (board q).code)

theorem bitmap_length (l : List (Finset q.X)) :
    ((l.map (board q).code).flatMap Replay.wrap).length = l.length * (2 * q.degree + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul l.length,
      Replay.wrap,List.length_append,Codec.nat_length,Cover.Board.length]
    change q.degree + 1 + q.degree + _ = _
    omega

theorem length : (encode q T).length = T.nodes.card + 1 + T.nodes.card * (2*q.degree+1) := by
  rw [encode,Replay.receipts,List.length_append,Codec.nat_length,List.length_map,
    bitmap_length,count]

theorem size (env : ℕ) : (encode q T).length ≤ volume q env ^ 7 := by
  have hn : 2 ≤ volume q env := by unfold volume; omega
  have hs : q.degree + 1 ≤ volume q env := by unfold volume; omega
  have hm : 2 * q.degree + 1 ≤ volume q env ^ 2 := by
    rw [pow_two]
    exact le_trans (by omega) (Nat.mul_le_mul hn hs)
  have ht : T.nodes.card ≤ volume q env ^ 2 :=
    T.count.trans ((Nat.le_add_right _ 1).trans hm)
  rw [length]
  exact Tables.Size.up hn (Tables.Size.header hn ht (by decide) hm) (by decide)

section Formulas

variable {α : Type} {Γ : Context α} (p : α → Instance) (t : ∀ i, Forest.Tree (p i).X)

theorem read (h : Word Γ (fun i => encode (p i) (t i))) :
    Cover.Roster Γ (fun i => board (p i)) (fun i => nodes (p i) (t i)) := by
  apply h.congr
  intro i
  rw [List.map_id]
  rfl

theorem make (hs : Num Γ (fun i => (p i).degree))
    (hb : Num Γ (fun i => 2 ^ (p i).degree))
    (test : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
      (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
      ∀ u : ∀ i, Finset (p (e i)).X,
        Cover.Shown Δ (fun i => board (p (e i))) u →
        Num Δ (fun i => bit (u i ∈ (t (e i)).nodes))) :
    Word Γ (fun i => encode (p i) (t i)) := by
  have all := Cover.enumerate (A := fun i => board (p i)) hs hb
  let n := fun i => (board (p i)).all.length
  have hit := test (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun z => (board (p z.1)).all.get z.2) (Archive.Visible.entries all)
  have kept := Archive.Visible.filter all (fun i u => decide (u ∈ (t i).nodes))
    (hit.congr fun _ => by simp only [decide_eq_true_eq])
  apply Word.congr kept
  intro i
  rw [List.map_id]
  rfl

private theorem star (q : Instance) (u : Finset q.X) :
    u ∈ (Forest.Tree.star q.X).nodes ↔ (u.card = q.degree ∧ u.card ≠ 0) ∨ u.card = 1 := by
  have e : u = Finset.univ ↔ u.card = q.degree :=
    ⟨fun h => h.symm ▸ Finset.card_univ,Finset.eq_univ_of_card u⟩
  simp only [Forest.Tree.star,Finset.mem_filter,Finset.mem_univ,true_and,e,Nat.pos_iff_ne_zero,
    Finset.card_eq_one]

theorem initial (hs : Num Γ (fun i => (p i).degree)) (hb : Num Γ (fun i => 2 ^ (p i).degree)) :
    Word Γ (fun i => encode (p i) (Forest.Tree.star (p i).X)) := by
  apply make p _ hs hb
  intro β Δ e k he u hu
  have h := Cover.Shown.card (A := fun i => board (p (e i))) (I := u) hu
  have root := bit_and (bit_eq_num h (hs.pull e k he)) (bit_not (bit_isZero h))
  have leaf := bit_eq_num h (Num.const Δ 1)
  apply (bit_not (bit_and (bit_not root) (bit_not leaf))).congr
  intro i
  rw [star,← not_or,not_not]

end Formulas
end GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire
