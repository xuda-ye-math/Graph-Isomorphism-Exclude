module

public import Isomorphism.LogSquared.AffineRAM.Linear
public import Isomorphism.Quartic.Affine.Short.Prepare
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-! # The short string call preserves the explicitly ordered intersection -/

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
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
open GI.RAM.ShortRead.Pullback (coset)
open GI.Quartic.Large.Linear.Jobs.ChartRAM
namespace Intersection
variable (K : GI.LogSquared.Cyclic.Block)
variable {m n : ℕ}

def job (s t : GeneratorCoset (Perm n)) (h : 2 ≤ n) :=
  WindowCall.request (Short.query s t) h

def result (s t : GeneratorCoset (Perm n)) (h : 2 ≤ n) :=
  (Short.ambient n).recover (Chief.test K (Short.query s t) h)

theorem checked {n : α → ℕ} (s t : ∀ i, GeneratorCoset (Perm (n i))) (h : ∀ i, 2 ≤ n i)
    (hn : Num Γ n)
    (a : Word Γ (fun i => (Payload.cosetCodec (n i)).put (s i)))
    (b : Word Γ (fun i => (Payload.cosetCodec (n i)).put (t i))) :
    Plays Γ (fun i => [(job (s i) (t i) (h i)).event K])
      (fun i => Meet.tag (result K (s i) (t i) (h i))) := by
  have d := GI.RAM.First.Quartic.Inflation.Affine.ShortDomain.prepare s t (hn.put.append (a.append b))
  have g := WindowCall.compare K (v := fun i => Short.query (s i) (t i))
    (d.congr fun i => (request (s i) (t i)).symm) h
  exact g.congr (fun _ => rfl) (fun i => recover (s i) (t i) _)

def log (s : GeneratorCoset (Perm n)) (h : 2 ≤ n)
    (r : Option (GeneratorCoset (Perm n))) : Script :=
  match r with
  | none => []
  | some t => [(job s t h).event K]

theorem apply {n : α → ℕ} (s : ∀ i, GeneratorCoset (Perm (n i)))
    (r : ∀ i, Option (GeneratorCoset (Perm (n i)))) (h : ∀ i, 2 ≤ n i)
    (hn : Num Γ n) (a : Word Γ (fun i => (Payload.cosetCodec (n i)).put (s i)))
    (b : Word Γ (fun i => Meet.tag (r i))) :
    Plays Γ (fun i => log K (s i) (h i) (r i))
      (fun i => Meet.tag ((r i).bind fun t => result K (s i) t (h i))) := by
  have f := Solvable.absent (fun i => MonoidHom.id (Perm (n i))) r
    (b.congr fun i => WindowCall.plain_reply (r i))
  apply Plays.cases f
  · apply (Plays.done (Word.bit (Γ.reindex (@Subtype.val α (fun i => r i = none))) false)).congr
    · intro i; rw [i.property]; rfl
    intro i; rw [i.property]; rfl
  let e := @Subtype.val α (fun i => ¬ r i = none)
  choose t ht using fun i => Option.ne_none_iff_exists.mp (show r (e i) ≠ none from i.property)
  have k : Word (Γ.reindex e) (fun i => (Payload.cosetCodec (n (e i))).put (t i)) := by
    apply ((b.reindex e).drop (Num.const _ 1)).congr
    intro i; dsimp only [Function.comp_apply]; rw [← ht i]; rfl
  apply (checked K (fun i => s (e i)) t (fun i => h (e i)) (hn.reindex e) (a.reindex e) k).congr
  · intro i; erw [← ht i]; rfl
  intro i; erw [← ht i]; rfl

end Intersection

end GI.LogSquared.ProjectionRAM.ModuleStep
end
