module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Letters

@[expose] public section

/-!
# Wire format for normalized domains

The tag distinguishes a trivial group from two ordered partitions. Only
the masks cross the recursive boundary. The paired generator tables
are recovered from them and the frame's ordered list.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open First.Quartic.LabelScheme TreeWire

section Packet

variable {q : Instance} {x : Frame history q} {k : ℕ}

def blocks (d : Display x (Fin k)) := List.ofFn d.D.block

def roster (d : Display x (Fin k)) :=
  Replay.receipts ((blocks d).map (board q).code)

def packet (d : Display x (Fin k)) (e : Display x (Fin 3)) :=
  Codec.nat.put 1 ++ (Replay.wrap (roster d) ++ roster e)

def encode : Displayed x → Bits
  | .trivial _ => Codec.nat.put 0
  | .product _ _ d _ e _ _ => packet d e

def hasParts : Displayed x → Prop
  | .trivial _ => False
  | .product .. => True

theorem roster_size (env : ℕ) (d : Display x (Fin k)) :
    (roster d).length ≤ volume q env ^ 4 := by
  have hn : 2 ≤ volume q env := by unfold volume; omega
  have hs : q.degree + 1 ≤ volume q env := by unfold volume; omega
  have hk : k ≤ q.degree := by simpa only [Fintype.card_fin] using d.parts.count
  have hm : 2 * q.degree + 1 ≤ volume q env ^ 2 := by
    rw [pow_two]
    exact le_trans (by omega) (Nat.mul_le_mul hn hs)
  rw [roster,Replay.receipts,List.length_append,Codec.nat_length,List.length_map,
    bitmap_length,blocks,List.length_ofFn]
  exact Tables.Size.header hn (Tables.Size.one (by omega)) (by decide) hm

theorem size (env : ℕ) (a : Displayed x) : (encode a).length ≤ volume q env ^ 6 := by
  have hn : 2 ≤ volume q env := by unfold volume; omega
  cases a with
  | trivial =>
    rw [encode,Codec.nat_length]
    exact Nat.one_le_pow _ _ (by omega)
  | product _ _ d _ e _ _ =>
    have hd := roster_size env d
    have he := roster_size env e
    have hm : 3 ≤ volume q env ^ 4 := (show 3 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hn 4)
    simp only [encode,packet,Replay.wrap,List.length_append,Codec.nat_length]
    rw [show 6 = 2 + 4 from rfl,pow_add]
    exact le_trans (by omega) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))

end Packet

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame history (q i)} {k : α → ℕ}
    {d : ∀ i, Display (x i) (Fin (k i))} {e : ∀ i, Display (x i) (Fin 3)}

abbrev Listed (Γ : Context α) (d : ∀ i, Display (x i) (Fin (k i))) :=
  Cover.Roster Γ (fun i => board (q i)) (fun i => blocks (d i))

theorem tag (a : ∀ i, Displayed (x i)) (h : Word Γ (fun i => encode (a i))) :
    Num Γ (fun i => bit (hasParts (a i))) := by
  apply h.headField.congr
  intro i
  cases a i
  · rw [encode,hasParts,bit_false not_false]
    simpa using field_zero 0 []
  rw [encode,packet,field_zero,hasParts,bit_true trivial]

theorem build (hd : Listed Γ d) (he : Listed Γ e) :
    Word Γ (fun i => packet (d i) (e i)) := by
  have a : Word Γ (fun i => roster (d i)) := (Word.congr hd fun i => by rw [List.map_id]; rfl)
  have b : Word Γ (fun i => roster (e i)) := (Word.congr he fun i => by rw [List.map_id]; rfl)
  exact Replay.tag 1 ((Replay.wrapping a).append b)

theorem read (h : Word Γ (fun i => packet (d i) (e i))) : Listed Γ d ∧ Listed Γ e := by
  constructor
  · apply (Replay.leading (Replay.payload h)).congr
    intro i
    rw [packet,Replay.body_tag,Replay.part_wrap,List.map_id]
    rfl
  apply (Replay.suffix (Replay.payload h)).congr
  intro i
  rw [packet,Replay.body_tag,Replay.rest_wrap,List.map_id]
  rfl

namespace Listed

variable (h : Listed Γ d)

include h

theorem count : Num Γ k :=
  (Archive.Visible.count h).congr fun _ => List.length_ofFn

theorem get (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Cover.Shown Γ (fun i => board (q i)) (fun i => (d i).D.block (j i)) := by
  apply (Archive.Visible.get h (fun i => (j i).cast List.length_ofFn.symm) hj).congr
  intro i
  simp only [blocks,List.get_eq_getElem,List.getElem_ofFn,Fin.val_cast,Fin.eta]

theorem entries : Cover.Shown (Γ.bindFin k) (fun z => board (q z.1))
    (fun z => (d z.1).D.block z.2) :=
  get (d := fun z : Σ i, Fin (k i) => d z.1) (Archive.Visible.liftFin h k)
    Sigma.snd (Num.finIndex Γ k)

end Listed
end GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire
