module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Matrices
public import Isomorphism.SingleExponential.Projection.Affine.Bounds
public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Characteristic
public import GIMachine.First.Layer.Mark

@[expose] public section

/-!
# Compiling a complete affine input on register zero

The original packet is consumed. The transformed packet keeps the size
bound and the paired representative, followed by the exact frame data.
The representative remains available to translate the eventual answer.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open Formula First GI.Faithful GI.Faithful.Layer GI.Tables
open GI.RAM.First.Quartic.Inflation.Affine (Chart input)

section Build

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {B U : ∀ a, Slice (t a).J} {j : ∀ a, Fin (t a).q}
    {p : ∀ a, GeneratorCoset ((t a).Source × (t a).Source)}
    (h : Linear.Read Γ N t B U j p) [v : ∀ a, (B a).VectorLayer (U a)]

include h v in
theorem chart : Chart Γ t B U j :=
  ⟨⟨h.packet.degree,h.packet.blocks,h.slot⟩,
    GI.RAM.QuarticProjection.Inflation.Linear.characteristic_num B U v h.packet.degree h.lower h.upper,h.lower,h.upper⟩

include h in
theorem prepare_word
    (hb : ∀ a, (t a).J.cover.denominator ≤ (B a).group)
    (e : ∀ a, Site ((t a).quotient (B a)) ((B a).passage (U a) (v a).strict.le) (j a) (p a)) :
    Word Γ (fun a => Codec.nat.put (N a) ++
      (Driver.frame ((Codec.permutation _).put (Wreath.square (t a).faithful (p a).rep)) ++
      input (t a) (B a) (U a) (hb a) (e a))) := by
  obtain ⟨hg,hr⟩ := h.parts
  have hw := (chart h).input_word hb e hg hr
  exact h.size.put.append ((First.Listed.Pack.frame_word hr).append hw)

end Build

structure Call where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  B : Slice t.J
  U : Slice t.J
  hb : t.J.cover.denominator ≤ B.group
  v : B.VectorLayer U
  j : Fin t.q
  a : GeneratorCoset (t.Source × t.Source)
  e : Site (t.quotient B) (B.passage U v.strict.le) j a

namespace Call

variable (z : Call)

def request := Linear.request z.N z.t z.B z.U z.j z.a

def saved := (Codec.permutation _).put (Wreath.square z.t.faithful z.a.rep)

end Call
end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine
