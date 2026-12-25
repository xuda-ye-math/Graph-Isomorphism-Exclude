module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Service
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Prepare
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Site

@[expose] public section

/-!
# From numbered affine transport to the solvable singleton service
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer ShortRead Formula
open GI.RAM.First.Quartic.Inflation.Solvable (Solver siteAnswer)

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ z, TopQuestion (d z)}
    {B U : ∀ z, Slice (t z).J} {j : ∀ z, Fin (t z).q}
    {a : ∀ z, GeneratorCoset ((t z).Source × (t z).Source)}

theorem answer_word (solve : Solver) (h : Read Γ N t B U j a)
    [v : ∀ z, (B z).VectorLayer (U z)] (hs : ∀ z, SolvableSection (B z).group (U z).group)
    (e : ∀ z, Site ((t z).quotient (B z)) ((B z).passage (U z) (v z).strict.le) (j z) (a z))
    (hl : ∀ z, 2^(a z).generators.length ≤ Nat.card ((t z).Source × (t z).Source)) :
    Word Γ (fun z => Pullback.reply (Wreath.square (t z).faithful)
      ((t z).leaves (B z) (U z) (hs z) (v z) (j z) (a z) (e z) (hl z)).data.answer) :=
  siteAnswer solve (Affine.chart h) hs e h.parts.1 h.parts.2 hl

theorem SolvableCall.answer (solve : Solver) : SolvableCall.FormulaAnswer := by
  let : ∀ z : SolvableCall, z.B.VectorLayer z.U := SolvableCall.v
  have h := request_read (d := SolvableCall.d) (N := SolvableCall.N) (t := SolvableCall.t)
    (B := SolvableCall.B) (U := SolvableCall.U) (j := SolvableCall.j) (a := SolvableCall.a)
    (First.Restrict.input SolvableCall.input)
  exact answer_word solve h SolvableCall.hs SolvableCall.e SolvableCall.hl

def solvable (k i : ℕ) (solve : Solver) : SolvableLeaf k i :=
  SolvableCall.leaf k i (SolvableCall.answer solve)

end GI.RAM.QuarticProjection.Inflation.Linear
