module

public import GIReduce.Query.Bounds
public import Isomorphism.SingleExponential.Auxiliary.Replay.Capacity

@[expose] public section

/-!
# Ordered sequences of matrices

Encode a sequence by length followed by length-prefixed records.
Headers and entries can both be read inside a subsequent loop.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed

def join (a b : Bits) := Replay.wrap a ++ b

def series {m : ℕ} (f : Fin m → Bits) := Replay.receipts (List.ofFn f)

variable {α : Type} {Γ : Formula.Context α} {u v : α → Bits} {n : α → ℕ}
    {f : ∀ i, Fin (n i) → Bits}

theorem join_word (a : Word Γ u) (b : Word Γ v) :
    Word Γ (fun i => join (u i) (v i)) :=
  (Replay.wrapping a).append b

theorem read_join (a : Word Γ (fun i => join (u i) (v i))) :
    Word Γ u ∧ Word Γ v :=
  ⟨(Replay.leading a).congr fun _ => Replay.part_wrap _ _,
    (Replay.suffix a).congr fun _ => Replay.rest_wrap _ _⟩

theorem series_word (hn : Num Γ n) (hf : Word (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Word Γ (fun i => series (f i)) := by
  apply (hn.put.append
    (Word.tabulateFin hn (f := fun i k => Replay.wrap (f i k)) (Replay.wrapping hf))).congr
  intro i
  simp only [series,Replay.receipts,List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

theorem series_count (h : Word Γ (fun i => series (f i))) : Num Γ n :=
  h.headField.congr fun _ => by rw [series,Replay.receipts,field_zero,List.length_ofFn]

theorem series_get (h : Word Γ (fun i => series (f i)))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f i (j i)) := by
  apply Replay.receipt (fun i => List.ofFn (f i)) h hj _
    (fun i => (List.ofFn (f i)).drop ((j i).val+1))
  intro i
  let q : Fin (List.ofFn (f i)).length := ⟨(j i).val,by simp⟩
  have e := @List.cons_get_drop_succ _ (List.ofFn (f i)) q
  simpa only [q,List.get_eq_getElem,List.getElem_ofFn] using e.symm

theorem series_entries (h : Word Γ (fun i => series (f i))) :
    Word (Γ.bindFin n) (fun z => f z.1 z.2) :=
  series_get (f := fun z : Σ i, Fin (n i) => f z.1) (h.liftFin n) Sigma.snd (Num.finIndex Γ n)

namespace Size

variable {N k t m : ℕ} (hN : 2 ≤ N)
open GI.Tables.Size

include hN

theorem wrapped {w : Bits} (hw : w.length ≤ N^k) : (Replay.wrap w).length ≤ N^(k+2) := by
  rw [Replay.wrap,List.length_append,Codec.nat_length]
  exact add hN (add hN hw (Nat.one_le_pow _ _ (by omega))) (up hN hw (by omega))

theorem joined {a b : Bits} (ha : a.length ≤ N^k) (hb : b.length ≤ N^t) :
    (join a b).length ≤ N^(max (k+2) t + 1) := by
  rw [join,List.length_append]
  exact plus hN (wrapped hN ha) hb

theorem sequence (f : Fin m → Bits) (hm : m ≤ N^t) (hf : ∀ i, (f i).length ≤ N^k) :
    (series f).length ≤ N^(t+(k+2)+1) := by
  have hs := GI.Query.flatMap_length_le (List.ofFn f) Replay.wrap (N^(k+2)) (by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact wrapped hN (hf i))
  rw [series,Replay.receipts,List.length_append,Codec.nat_length]
  rw [List.length_ofFn] at hs ⊢
  exact (Nat.add_le_add_left hs _).trans (header hN hm (by omega : 1 ≤ k+2) le_rfl)

end Size

end GI.RAM.Auxiliary.SingleExponential.Double
