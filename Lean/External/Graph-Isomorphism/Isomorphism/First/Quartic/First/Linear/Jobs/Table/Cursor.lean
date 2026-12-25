module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Sweep
public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# A stateful cursor for an interrupted scan

An index, a framed accumulator and the unused suffix of the supplied
answers form the whole record. An interrupted update leaves this record
unchanged. In particular the pending request need not fit in the space
reserved for a completed accumulator.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Fold

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers.Batch

variable {n : ℕ} {l : Fin n → Script} {b : Bool} {v : Bits}

def record (u : ℕ → Bits) (x : Cursor l b v) :=
  Codec.nat.put x.pos ++ (Driver.frame (u x.pos) ++ x.rest)

theorem bound (u : ℕ → Bits) (x : Cursor l b v) {T B : ℕ}
    (ht : x.rest.length ≤ T) (hu : ∀ j ≤ n, (u j).length ≤ B) :
    (record u x).length ≤ n + 1 + (2 * B + 1 + T) := by
  have := x.within
  have := hu x.pos x.within
  rw [record,List.length_append,List.length_append,Codec.nat_length,Driver.frame_length]
  omega

theorem advance (u : ℕ → Bits) (x : Cursor l b v) (h : x.pos < n) :
    let result := report (u (x.pos+1)) (x.port h).complete (x.port h).tail
    (if result.headD false then record u x
      else Codec.nat.put (x.pos+1) ++ result.drop 1) = record u x.next := by
  cases e : (x.port h).complete with
  | false =>
    rw [x.paused h e]
    rfl
  | true =>
    obtain ⟨hp,ht⟩ := x.advanced h e
    simp only [report,ite_true,record,hp,ht]
    rfl

theorem exhausted (u : ℕ → Bits) (x : Cursor l b v) (h : ¬ x.pos < n) :
    false :: (record u x).drop (x.pos+1) = report (u n) b v := by
  have he : x.pos = n := Nat.le_antisymm x.within (Nat.le_of_not_lt h)
  obtain ⟨hb,hv⟩ := x.exhausted he
  subst b
  rw [record,he,hv,← Codec.nat_length n,List.drop_left]
  rfl

variable {α : Type} {Γ : Formula.Context α}

theorem isLess {i m : α → ℕ} (hi : Num Γ i) (hm : Num Γ m) :
    Num Γ (fun a => bit (i a < m a)) := by
  apply (hi.iteLt hm (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

variable {N : α → ℕ} {p : ∀ i, Fin (N i) → Script} {c : α → Bool} {y : α → Bits}
    {u : α → ℕ → Bits} (x : ∀ i, Cursor (p i) (c i) (y i))

theorem read (h : Word Γ (fun i => record (u i) (x i))) :
    Num Γ (fun i => (x i).pos) ∧ Word Γ (fun i => u i (x i).pos) ∧
      Word Γ (fun i => (x i).rest) :=
  ⟨h.headField.congr (fun _ => field_zero _ _),
    Fields.split ((h.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _))⟩

def Turn (Γ : Formula.Context α) (N : α → ℕ) (p : ∀ i, Fin (N i) → Script)
    (u : α → ℕ → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ a, Fin (N (e a)), Num Δ (fun a => (j a).val) →
      Word Δ (fun a => u (e a) (j a).val) →
      Plays Δ (fun a => p (e a) (j a)) (fun a => u (e a) ((j a).val+1))

theorem Turn.pull (h : Turn Γ N p u) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Turn Δ (fun a => N (e a)) (fun a => p (e a)) (fun a => u (e a)) := by
  intro γ Λ f k
  exact h (e := e ∘ f) ⟨k.port ∘ inc.port,fun j b =>
    (k.value (inc.port j) b).trans (inc.value j (f b))⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers.Fold
