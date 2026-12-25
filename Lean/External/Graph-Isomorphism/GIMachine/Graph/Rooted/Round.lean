module

public import GIMachine.Graph.Rooted.Step

@[expose] public section

/-!
# A complete adaptive round

The three requests below are ordinary requests of the original solver.
Their input strings are determined by the numerical formulas, and each
subsequent formula consumes the reply to the actual preceding request.
-/

namespace GI.Graph.Rooted

structure Round {d : ℕ} (f : StringSolver d) (p : Picture) (x : ℕ) (data : Bits)
    (w : ℕ) (a b c : Request d) : Prop where
  first : a.payload.encode = askEqual p x data
  second : b.payload.encode = askColor p (replyBits a (f a))
  third : c.payload.encode = askEdge p (replyBits b (f b))
  fitFirst : Fits w a
  fitSecond : Fits w b
  fitThird : Fits w c

namespace Picture.Represents

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k d w x : ℕ}
    {p : Picture} {label : V → ℕ} {h : p.Represents G R k label}
    {data : Bits} {f : StringSolver d}

private theorem short {q : Request d} (e : Numbering q) (hf : Compressed f)
    (he : Fits w e.request) : (e.decode (f e.request)).elems.length ≤ w*w := by
  rw [Numbering.decode_length]
  exact hf.reply he

theorem Valid.round (hs : h.Valid w x data) (hf : Compressed f)
    (hg : GammaHat d (liftGroup (stageGroup G R k)))
    (hw : 1 ≤ w) (hv : Nat.card V ≤ w) (ha : flagDegree G R k ≤ w) :
    ∃ a b c : Request d, Round f p x data w a b c ∧
      h.step.Valid w (p.fresh.size * p.fresh.size) (replyBits c (f c)) := by
  obtain ⟨s,hs,ht⟩ := hs
  let e₁ := h.equalNumbers hg s
  have fit₁ := h.equal_fits hg hw ha s hs
  let r₁ := e₁.decode (f e₁.request)
  let e₂ := h.colorNumbers hg r₁
  have fit₂ := h.color_fits hg hw hv r₁ (short e₁ hf fit₁)
  let r₂ := e₂.decode (f e₂.request)
  let e₃ := h.edgeNumbers hg r₂
  have fit₃ := h.edge_fits hg hw hv r₂ (short e₂ hf fit₂)
  let r₃ := e₃.decode (f e₃.request)
  refine ⟨e₁.request,e₂.request,e₃.request,
    ⟨h.equal_wire hg s ht,?_,?_,fit₁,fit₂,fit₃⟩,?_⟩
  · rw [e₁.decode_bits]
    exact h.color_wire hg s r₁
  · rw [e₂.decode_bits]
    exact h.edge_wire hg r₁ r₂
  · rw [e₃.decode_bits]
    exact h.edge_valid hg r₂ r₃ (short e₃ hf fit₃)

end Picture.Represents
end GI.Graph.Rooted
