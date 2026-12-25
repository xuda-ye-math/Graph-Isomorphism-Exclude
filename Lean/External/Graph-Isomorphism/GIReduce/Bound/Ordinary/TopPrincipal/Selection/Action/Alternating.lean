module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Motion
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Extension

@[expose] public section

/-!
# Alternating slots from a simultaneous presentation

The chosen identification of the simple quotient with a natural
alternating group supplies the action on the matrix module.
-/

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.FiniteAlgebra GI.Vector.Coordinates

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (A : S.Actions) (i : z.family.I)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (e : z.family.T i ≃* alternatingGroup Ω) (h7 : 7 ≤ Nat.card Ω)

def alternatingSlot : Alternating.Slot E (S.V i) where
  Ω := Ω
  large := (by decide : 6 ≤ 7).trans h7
  dim := inferInstanceAs (Module.Finite E (Fin (S.n i) → E))
  nontrivial := by
    have : NeZero (S.n i) := ⟨ne_zero_of_lt ((by decide : 0 < 2).trans_le (S.hn i))⟩
    exact inferInstanceAs (Nontrivial (Fin (S.n i) → E))
  ρ := (A i).projective.comap e.symm.toMonoidHom
  simple W hW := by
    apply (A i).simple W
    intro t
    obtain ⟨g, rfl⟩ := e.symm.surjective t
    exact hW g

end GI.Vector.Affine.Frame.Selection.Presentation
