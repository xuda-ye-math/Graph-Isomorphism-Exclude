module

public import Isomorphism.SingleExponential.Chief.Render.Sites
public import Isomorphism.SingleExponential.Chief.Render.Orbit
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Algebra

@[expose] public section

/-!
# Separating small slots from retained letters in a visible position
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a)
include h ha

theorem splitSites :
    ∃ (P : α → Prop), Num Γ (fun i => bit (P i)) ∧
      (∃ b : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Small,
        Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => (b i).val) ∧
        (fun i : Subtype P => a i.val) = (fun i => Sum.inl (b i))) ∧
      ∃ (j : ∀ i : {i // ¬ P i}, ((z i.val).atom (r i.val)).Big)
        (t : ∀ i : {i // ¬ P i}, RetainedLetters (((z i.val).atom (r i.val)).labels (j i))),
        Active (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => z i.val) (fun i => (j i).val) ∧
        Num (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => (t i).2.val.val) ∧
        (fun i : {i // ¬ P i} => a i.val) =
          (fun i : {i // ¬ P i} => ((z i.val).atom (r i.val)).letter (j i) (t i)) := by
  let P := fun i => ((z i).atom (r i)).offset (a i) = 0
  refine ⟨P,bit_isZero (h.offsetOf ha),?_,?_⟩
  · choose b hb using fun i : Subtype P =>
      (((z i.val).atom (r i.val)).offset_zero (a i.val)).mp i.property
    refine ⟨b,?_,funext hb⟩
    exact (h.slotOf ha).weaken (Δ := Γ.reindex (@Subtype.val α P)) (e := @Subtype.val α P) ⟨id,fun _ _ => rfl⟩ |>.congr
      (fun i => congrArg ((z i.val).atom (r i.val)).original (hb i))
  · let e := @Subtype.val α (fun i => ¬ P i)
    have neq (i : {i // ¬P i}) :
        ∃ (j : ((z i.val).atom (r i.val)).Big)
          (t : RetainedLetters (((z i.val).atom (r i.val)).labels j)),
          a i.val = ((z i.val).atom (r i.val)).letter j t := by
      rcases v : a i.val with b | ⟨⟨j,c⟩,x⟩
      · exact (i.property ((((z i.val).atom (r i.val)).offset_zero _).mpr ⟨b,v⟩)).elim
      exact ⟨j,⟨c,x⟩,rfl⟩
    choose j t he using neq
    refine ⟨j,t,?_,?_,funext he⟩
    · exact ((h.slotOf ha).weaken (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).congr
        (fun i => congrArg ((z i.val).atom (r i.val)).original (he i))
    apply (((h.offsetOf ha).reindex e).sub (Num.const _ 1)).congr
    intro i
    rw [Function.comp_apply,show a (e i) = _ from he i]
    exact Nat.add_sub_cancel _ _

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
