module

public import Isomorphism.First.Quartic.Large.Second.Layout
public import Isomorphism.First.Quartic.Diagonal.Visible

@[expose] public section

/-!
# Preparing the diagonal call

The caller's saved word becomes the tail of the continuation. The two
fields in front of it preserve the short packet and the top coset. All
temporary registers are empty again when the child takes control.
-/

namespace GI.Quartic.Large.Whole

open GI.RAM GI.RAM.Formula
open GI.RAM.ShortRead
open GI.RAM.ShortRead.Second (keep keep_word)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)
open GI.Graph.FirstPlans.Alternative.Promoted (held)

private structure Hit where
  d : ℕ
  r : Faithful.Short d
  z : GeneratorCoset r.Top
  w : Bits

private def view : Context Hit :=
  ⟨Bool,fun b t => if b then t.r.encode else true :: t.r.topWire t.z⟩

private def loc (k : ℕ) (b : Bool) := if b then 32+k else 0

private def addr (k : ℕ) : Option Bool → ℕ
  | none => 29+k
  | some b => loc k b

private theorem save_word : Word (view.adjoin Hit.w) (fun t => keep t.r t.z t.w) := by
  let Γ := view.adjoin Hit.w
  have hs : Word Γ (fun t => t.r.encode) := Word.input Γ (some true)
  have ht : Word Γ (fun t => true :: t.r.topWire t.z) := Word.input Γ (some false)
  have hz : Word Γ (fun t => t.r.topWire t.z) :=
    (ht.drop (Num.const Γ 1)).congr fun _ => rfl
  exact keep_word (r := Hit.r) (z := Hit.z) hs hz (Word.input Γ none)

private theorem child_word :
    Word view (fun t => (t.r.diagonalInput t.r.computed t.z).payload.encode) := by
  have hs : Word view (fun t => t.r.encode) := Word.input view true
  have ht : Word view (fun t => true :: t.r.topWire t.z) := Word.input view false
  have hz : Word view (fun t => t.r.topWire t.z) :=
    (ht.drop (Num.const view 1)).congr fun _ => rfl
  exact Diagonal.child (r := Hit.r) (z := Hit.z) hs hz

theorem to_child (k : ℕ) :
    ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧ ∀ {d : ℕ} (n : ℕ) (r : Faithful.Short d)
      (z : GeneratorCoset r.Top) (w : Bits) (N : ℕ),
      r.topQuestion.Good (some z) → r.measure ≤ N → w.length ≤ N →
      Batch p (extra (k := k) (d := d) n (r.topReply (some z)) w r.encode)
        (held n (r.diagonalInput r.computed z).payload.encode (keep r z w)) (b N) := by
  obtain ⟨p,f,hf,hp⟩ := save_word.assign (addr k) (base := 33+k) (dst := 29+k)
    (by rintro (_ | (_ | _)) <;> simp [addr,loc]) (by omega)
  obtain ⟨q,g,hg,hq⟩ := child_word.assign (loc k) (base := 33+k) (dst := 0)
    (by rintro (_ | _) <;> simp [loc]) (by omega)
  have h := Poly.input.add wires_poly
  have hu := ((Poly.const 2).mul Poly.input).add (Poly.const 1)
  refine ⟨.seq (.seq p q) (clear (32+k)),_,
    ((Poly.const 1).add (((Poly.const 1).add (hf.comp h)).add (hg.comp h))).add hu,?_⟩
  intro d n r z w N hz hr hw a
  let t : Hit := ⟨d,r,z,w⟩
  let v := r.topReply (some z)
  have hv : v.length ≤ N+wires N := by
    have ht := top_size r z hz hr
    unfold v
    rw [Faithful.Short.some_top,List.length_cons]
    omega
  have he : r.encode.length ≤ N := (Nat.le_add_left _ _).trans hr
  have e₁ := hp (extra n v w r.encode a) t (N+wires N)
    (by
      rintro (_ | (_ | _))
      · exact extra_saved a n v w _
      · exact extra_zero a n v w _
      · exact extra_copy a n v w _)
    (by
      rintro (_ | (_ | _))
      · exact hw.trans (Nat.le_add_right _ _)
      · exact hv
      · exact he.trans (Nat.le_add_right _ _))
    (by rw [extra_saved]; omega) (fun i hi => extra_free a n v w _ i (.inr hi))
  let u := keep r z w
  have e₂ := hq (extra n v u r.encode a) t (N+wires N)
    (by
      rintro (_ | _)
      · exact extra_zero a n v u _
      · exact extra_copy a n v u _)
    (by
      rintro (_ | _)
      · exact hv
      · exact he.trans (Nat.le_add_right _ _))
    (by rw [extra_zero]; exact hv) (fun i hi => extra_free a n v u _ i (.inr hi))
  rw [extra_update] at e₁
  rw [extra_slot] at e₂
  have e₃ := clear_copy k d n (r.diagonalInput r.computed z).payload.encode u r.encode a
  exact ((e₁.seq e₂).seq e₃).mono (by omega)

end GI.Quartic.Large.Whole
