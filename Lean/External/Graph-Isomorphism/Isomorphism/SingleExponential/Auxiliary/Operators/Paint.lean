module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paint
public import Isomorphism.SingleExponential.Auxiliary.Forest.ShortMasks
public import GIMachine.Quartic.Binary.Basic
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-!
# Physical enumeration of the small paint assignments

Scan fixed-width binary words in order. Decode the prescribed number of
fields, repack them and compare with the original. Equality enforces both
the cost bound and the canonical padding, including for malformed input.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.PaintRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators.PaintOrder
open GI.Position.Equalizer GI.Tables.Label.Frontier
open scoped Classical

section Decode

variable {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)

def read (w : Bits) (x : X) := Replay.part ((Replay.rest^[d.points.idxOf x]) w)

private theorem wrap_eq : Coloring.bit.list.put = Replay.wrap := by
  funext v
  have h : v.flatMap Coloring.bit.put = v := by
    induction v <;> simp_all [Coloring.bit]
  exact congrArg (Codec.nat.put v.length ++ ·) h

omit [Fintype X] in
private theorem read_raw (c : Coloring.Paint X) (l : List X) (tail : Bits) (x : X)
    (hx : x ∈ l) : Replay.part ((Replay.rest^[l.idxOf x]) ((l.map c).flatMap Replay.wrap ++ tail)) =
      c x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,List.append_assoc]
    by_cases ha : x = a
    · subst a
      simp
    rw [List.idxOf_cons_ne _ (Ne.symm ha),Function.iterate_succ_apply,Replay.rest_wrap]
    exact ih (List.mem_cons.mp hx |>.resolve_left ha)

theorem read_pack (c : Coloring.Paint X) : read d (pack d c) = c := by
  funext x
  simp only [read,pack,raw,wrap_eq]
  exact read_raw c d.points _ x (d.full x)

theorem valid {w : Bits} (hw : w.length = 4001 * Fintype.card X) :
    w ∈ Set.range (code d) ↔ pack d (read d w) = w := by
  constructor
  · rintro ⟨c,rfl⟩
    rw [Operators.PaintOrder.code,read_pack]
  intro e
  exact ⟨⟨read d w,(pack_length _ _).mp ((congrArg List.length e).trans hw)⟩,e⟩

end Decode

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem bitmaps (hn : Num Γ n) (hb : Num Γ (fun i => 2 ^ n i)) :
    Archive.Visible Γ (fun _ => bitmap) (fun i => masks (n i)) := by
  let m := fun i => (masks (n i)).length
  apply Archive.visible (hb.congr fun i => (count (n i)).symm)
  let q := fun z : Σ i, Fin (m i) => n z.1
  let Y := fun z : Σ i, Fin (m i) => (masks (n z.1)).get z.2
  have hy : Num (Γ.bindFin m) (fun z => (First.Quartic.Terminal.address (Y z)).val) :=
    (Num.finIndex Γ m).congr fun z =>
      (congrArg Fin.val (First.Quartic.Terminal.mask_rank (z.2.cast (count (n z.1))))).symm
  have h := First.Quartic.Terminal.memberWord (Γ := (Γ.bindFin m).bindFin q)
    (m := fun z => q z.1) (Y := fun z => Y z.1) (i := fun z => z.2)
    ((hn.liftFin m).liftFin q) ((hb.liftFin m).liftFin q) (hy.liftFin q)
    (Num.finIndex (Γ.bindFin m) q)
  apply (Word.tabulateFin (hn.liftFin m) (f := fun z j => [decide (j ∈ Y z)]) h).congr
  intro z
  change (List.ofFn ((fun b => [b]) ∘ fun j => decide (j ∈ Y z))).flatten = bitmap (Y z)
  rw [← List.map_ofFn]
  suffices ∀ v : Bits, (v.map (fun b => [b])).flatten = v from this _
  intro v
  induction v <;> simp_all

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (d : ∀ i, Tables.Subset.Domain (X i)) {w : α → Bits}

theorem repack (hn : Num Γ (fun i => Fintype.card (X i))) (h : Word Γ w) :
    Word Γ (fun i => pack (d i) (read (d i) (w i))) := by
  let s := fun i => Fintype.card (X i)
  have a : Word Γ (fun i => raw (d i) (read (d i) (w i))) := by
    let part := fun i (j : Fin (s i)) => Replay.part ((Replay.rest^[j.val]) (w i))
    have r := Replay.leading (Replay.retreat (h.liftFin s) (Num.finIndex Γ s))
    apply (Word.tabulateFin hn (f := fun i j => Replay.wrap (part i j)) (Replay.wrapping r)).congr
    intro i
    rw [raw, wrap_eq, ← Ordered.listing (d i),List.map_map,List.flatMap_map,List.flatMap_def,
      ← List.ofFn_eq_map]
    congr 2
    funext j
    simp [read,← Ordered.rank,part,Ordered.slot]
  exact a.append (Quartic.Binary.zeros (((Num.const _ 4001).mul hn).sub a.length))

theorem enumerate (hn : Num Γ (fun i => Fintype.card (X i)))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    Archive.Visible Γ (fun i => code (d i)) (fun i => tests (d i)) := by
  let n := fun i => 4001 * Fintype.card (X i)
  let m := fun i => (words (n i)).length
  have b := bitmaps ((Num.const _ 4001).mul hn) (ShortRAM.cap hb 4001)
  have all : Archive.Visible Γ (fun _ => id) (fun i => words (n i)) := by
    apply Word.congr b
    intro i
    simp only [List.map_id,words,n]
  have r := repack (Γ := Γ.bindFin m) (fun z => d z.1) (hn.liftFin m) all.entries
  have hit := Affine.Principal.equal_num r all.entries
  have k : Archive.Visible Γ (fun _ => id) (fun i => kept (d i)) := by
    apply Archive.Visible.filter all
    apply hit.congr
    intro z
    have hw : ((words (n z.1)).get z.2).length = n z.1 := by
      obtain ⟨Y,_,e⟩ := List.mem_map.mp (List.get_mem (words (n z.1)) z.2)
      rw [← e]
      exact List.length_ofFn
    simp only [id_eq,decide_eq_true_eq,valid _ hw]
  apply Word.congr k
  intro i
  simp only [List.map_id, coded]

theorem color (c : ∀ i, Coloring.Tests (X i)) (h : Word Γ (fun i => code (d i) (c i)))
    (x : ∀ i, X i) (hx : Num Γ (fun i => (Ordered.number (d i) (x i)).val)) :
    Word Γ (fun i => (c i).val (x i)) := by
  apply (Replay.leading (Replay.retreat h hx)).congr
  intro i
  exact congrFun (read_pack (d i) (c i).val) (x i)

end GI.RAM.Auxiliary.SingleExponential.PaintRAM
