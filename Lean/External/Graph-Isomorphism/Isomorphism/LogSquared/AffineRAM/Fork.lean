module

public import Isomorphism.LogSquared.AffineRAM.Second

@[expose] public section

/-! # The transcript of the two-child recursion is visible from the cut and input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
namespace Split
variable (E : Simple K j)
open GI.RAM.First.Quartic.Inflation.Affine
variable {x : α → Positive j} {C : ∀ i, (x i).M.Cut}
    {l : α → Script} {y : α → Bits}
    {a : ∀ i, ((x i).quotient (C i)).x.Reply}

theorem following (hx : Word Γ (fun i => (x i).input))
    (hc : Word Γ (fun i => (x i).rowsOf (C i)))
    (ha : Word Γ (fun i => output ((x i).quotient (C i)) (a i)))
    (he : ∀ i, Tail (x i) (C i) (a i) (l i) (y i)) :
    Plays Γ l y := by
  let P := fun i => (a i).answer = none
  have ht := Solvable.absent (fun i => (x i).u) (fun i => (a i).answer) ha
  apply Plays.cases (P := P) ht
  · apply (Plays.done (Word.bit _ false)).congr
    · intro i
      rcases he i.val with e | ⟨g,h,_⟩
      · exact e.2.1.symm
      exact False.elim (by have b : (a i.val).answer = none := i.property; rw [b] at h; contradiction)
    · intro i
      rcases he i.val with e | ⟨g,h,_⟩
      · exact e.2.2.symm
      exact False.elim (by have b : (a i.val).answer = none := i.property; rw [b] at h; contradiction)
  · let f := @Subtype.val α (fun i => ¬ P i)
    choose g eq hg r good using fun i : { i // ¬ P i } =>
      (he (f i)).resolve_left (fun h => i.property h.1)
    have hw : Word (Γ.reindex f)
        (fun i => (Payload.cosetCodec (x (f i)).m).put ((g i).project (x (f i)).u)) := by
      apply ((ha.reindex f).drop (Num.const _ 1)).congr
      intro i
      dsimp only [Function.comp_apply,output,reply]
      rw [eq i]
      rfl
    exact (residual (x := fun i => x (f i)) (C := fun i => C (f i))
      (hx.reindex f) (hc.reindex f) g hg (fun i => (a (f i)).short _ (eq i)) hw r).congr
        (fun i => (good i).1.symm) (fun i => (good i).2.symm)

theorem fork (hx : Word Γ (fun i => (x i).input))
    (hc : Word Γ (fun i => (x i).rowsOf (C i)))
    (he : ∀ i, Fork (x i) (C i) (l i) (y i)) :
    Plays Γ l y := by
  obtain ⟨hn,h⟩ := Problem.read (fun i => (x i).toProblem) hx
  choose a b hb using he
  have p := Change.quotient h C hc
  have q := Plays.ask ((Word.bit _ true).append (hn.put.append p))
    (fun i => output ((x i).quotient (C i)) (a i))
  apply Plays.congr (l := fun i => [send ((x i).quotient (C i)) (a i)] ++ b i)
    (u := y) _ (fun i => (hb i).1.symm) (fun _ => rfl)
  apply Plays.bind q
  intro β f w
  exact following (x := fun i => x (f i)) (C := fun i => C (f i))
    (a := fun i => a (f i)) (hx.reindex f) (hc.reindex f) w (fun i => (hb (f i)).2)

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
