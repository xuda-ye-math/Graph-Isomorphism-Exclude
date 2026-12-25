module

public import Isomorphism.First.Alternative.Short.Number.Generators
public import Isomorphism.First.Alternative.Short.Number.Coset
public import Isomorphism.First.Alternative.Short.Compress.Price

@[expose] public section

/-!
# Translating the original two-packet request to one internal request

The program uses the two base degrees and aligned generator positions
of the original packet. It generates the ambient group and denominator,
numbers the cosets, and compresses all four lists independently.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful

theorem raw_word {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)} (w : Word Γ (fun a => (r a).encode)) :
    Word Γ (fun a => (r a).raw.encode) := by
  obtain ⟨t,l⟩ := parseShort (r := r) w
  have h := shape (r := r) t l
  have g := ambient h t l
  have b := relations h t
  have x := h.coset (fun a => (r a).left) t.left l.left
  have y := h.coset (fun a => (r a).right) t.right l.right
  exact h.degree.put.append (Word.append g (Word.append b (x.append y)))

abbrev Item := Σ d, Short d

def wire (r : Item) := r.2.encode

theorem raw_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k d (r : Short d) (s : State),
      (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo (P k) (s.set 0 r.encode) (s.set 0 r.raw.encode) (A*r.measure^b) := by
  obtain ⟨P,A,b,H⟩ := Restrict.single_program
    (raw_word (d := Sigma.fst) (r := Sigma.snd) (Restrict.input wire))
  refine ⟨fun k => P (k+2),A,b,?_⟩
  intro k d r s hh
  have h := H (k+2) ⟨d,r⟩ s (fun i hi => hh i (by omega))
  have e : (wire ⟨d,r⟩).length+1 ≤ r.measure := by
    change r.encode.length+1 ≤ 16+r.encode.length
    omega
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _))

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k d (r : Short d) (s : State),
      (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo (P k) (s.set 0 r.encode) (s.set 0 r.internal.payload.encode) (A*r.measure^b) := by
  obtain ⟨P,A,b,H⟩ := raw_program
  obtain ⟨Q,C,e,K⟩ := Short.compress_measure
  refine ⟨fun k => .seq (P k) (Q k),1+A+C,max b e,?_⟩
  intro k d r s hh
  have hm : 0 < r.measure := (by decide : 0 < 16).trans_le r.min_measure
  have h := (H k d r s hh).seq (K k d r s hh)
  apply h.mono
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ hm)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (le_max_left _ _))))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (le_max_right _ _)))

end GI.RAM.ShortRead
