module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Laws
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Alternating
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.SimpleSlots

@[expose] public section

/-!
# Quotient families for the selected matrix factors

A natural alternating quotient of degree at least seven receives
its dual-line quotient family. Every remaining simple factor receives
the identity quotient. All choices are compatible with the actual
lift of each group element on the selected modules.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection.Presentation

open Module GI.Vector.Coordinates

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (A : S.Actions)

theorem letter_compat (g : N.G) (i : z.family.I) (hi : z.isAlternating i) :
    let hj := (z.alternating_stable g i).mpr hi
    Alternating.Intertwines
      (S.alternatingSlot A (z.π g i) (z.letterModel _ hj) (z.letterSeven _ hj)).ρ
      (S.alternatingSlot A i (z.letterModel i hi) (z.letterSeven i hi)).ρ
      (z.letterMove g i _ rfl hi hj) (S.lift g i) := by
  intro hj
  exact S.alternating_motion A g i (z.letterModel _ hj).symm.toMonoidHom
    (z.letterModel i hi).symm.toMonoidHom (z.letterMove g i _ rfl hi hj)
    (z.letterMove_apply g i _ rfl hi hj)

def simpleSlots : SimpleSlots S.motion where
  positive i := by
    change 0 < finrank E (Fin (S.n i) → E)
    rw [finrank_pi,Fintype.card_fin]
    exact (by decide : 0 < 2).trans_le (S.hn i)
  C := z.isAlternating
  dec := Classical.decPred _
  stable := z.alternating_stable
  slot i hi := S.alternatingSlot A i (z.letterModel i hi) (z.letterSeven i hi)
  e := z.letterMove
  one := z.letterMove_one
  mul := z.letterMove_mul
  compat := S.letter_compat A

theorem simpleSlots_size (i : z.family.I) :
    Fintype.card ((S.simpleSlots A).pieces i).I ≤ S.n i ^ 32 := by
  have h := (S.simpleSlots A).size i
  change _ ≤ finrank E (Fin (S.n i) → E) ^ 32 at h
  rwa [finrank_pi,Fintype.card_fin] at h

end GI.Vector.Affine.Frame.Selection.Presentation
