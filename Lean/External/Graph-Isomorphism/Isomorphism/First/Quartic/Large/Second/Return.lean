module

public import Isomorphism.First.Quartic.Large.Second.Layout
public import Isomorphism.First.Quartic.Diagonal.Visible

@[expose] public section

/-!
# Recovering the original short reply

Decode the two fields of the continuation, pull the child generators
and representative back to the source action, and put back the exact
suffix held across the original call.
-/

namespace GI.Quartic.Large.Whole

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead
open GI.RAM.ShortRead.Second (keep read_keep)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)
open GI.Graph.FirstPlans.Alternative.Promoted (held)

private structure Returned where
  d : ℕ
  r : Faithful.Short d
  z : GeneratorCoset r.Top
  v : (r.diagonalInput r.computed z).Reply
  w : Bits

private def input (t : Returned) := (t.r.diagonalInput t.r.computed t.z).encodeReply t.v
private def prior (t : Returned) := keep t.r t.z t.w
private def result (t : Returned) := t.r.wireReply (t.r.restore t.r.computed t.z t.v)

private def ports : Context Returned := ⟨Bool,fun b => if b then prior else input⟩

private theorem result_word : Word ports result := by
  have h : Word ports prior := Word.input ports true
  obtain ⟨hr,hz,_⟩ := read_keep (r := Returned.r) (z := Returned.z) (w := Returned.w) h
  exact Diagonal.restored (r := Returned.r) (z := Returned.z) (v := Returned.v) hr hz
    (Word.input ports false)

private theorem tail_word : Word (First.Restrict.single prior) Returned.w :=
  (read_keep (r := Returned.r) (z := Returned.z) (w := Returned.w)
    (First.Restrict.input prior)).2.2

private def room (N : ℕ) := 3*N + 2*wires N + 2 + N^15

private theorem polynomial : Poly room :=
  ((((Poly.const 3).mul Poly.input).add ((Poly.const 2).mul wires_poly)).add
    (Poly.const 2)).add (poly_pow 15)

theorem from_child (k : ℕ) :
    ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧ ∀ {d : ℕ} (n : ℕ) (r : Faithful.Short d)
      (z : GeneratorCoset r.Top) (w : Bits) (N : ℕ) (v : (r.diagonalInput r.computed z).Reply),
      r.topQuestion.Good (some z) → r.measure ≤ N → w.length ≤ N →
      (r.diagonalInput r.computed z).Good v →
      Batch p (held (k := k) (d := d) n
        ((r.diagonalInput r.computed z).encodeReply v) (keep r z w))
        (held n (r.wireReply (r.restore r.computed z v)) w) (b N) := by
  obtain ⟨p,f,hf,hp⟩ := result_word.assign (fun b : Bool => if b then 29+k else 0)
    (base := 32+k) (dst := 0) (by rintro (_ | _) <;> simp) (by omega)
  obtain ⟨q,g,hg,hq⟩ := tail_word.assign (fun _ => 29+k) (base := 32+k) (dst := 29+k)
    (fun _ => by omega) (by omega)
  refine ⟨.seq p q,_,((Poly.const 1).add (hf.comp polynomial)).add (hg.comp polynomial),?_⟩
  intro d n r z w N v hz hr hw hv a
  let t : Returned := ⟨d,r,z,v,w⟩
  have hi : (input t).length ≤ room N :=
    (diagonal_size r z v hv hr).trans (Nat.le_add_left _ _)
  have hkeep : (prior t).length ≤ room N := by
    have ht := top_size r z hz hr
    have he : r.encode.length ≤ N := (Nat.le_add_left _ _).trans hr
    change (keep r z w).length ≤ _
    rw [keep,List.length_append,List.length_append,Driver.frame_length,Driver.frame_length,room]
    omega
  have e₁ := hp (held n (input t) (prior t) a) t (room N)
    (by
      rintro (_ | _)
      · exact held_zero a n _ _
      · exact held_saved a n _ _)
    (by rintro (_ | _); exact hi; exact hkeep)
    (by rw [held_zero]; exact hi) (fun i h => held_free a n _ _ i (.inr h))
  have e₂ := hq (held n (result t) (prior t) a) t (room N)
    (fun _ => held_saved a n _ _) (fun _ => hkeep)
    (by rw [held_saved]; exact hkeep) (fun i h => held_free a n _ _ i (.inr h))
  rw [held_slot] at e₁
  rw [held_update] at e₂
  exact e₁.seq e₂

end GI.Quartic.Large.Whole
