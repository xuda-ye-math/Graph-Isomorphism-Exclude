module

public import Isomorphism.SingleExponential.Chief.Mixed.Test
public import Isomorphism.First.Enumeration.Mixed.Evaluation.Solve

@[expose] public section

/-!
# Lifting the compressed reply and the full kernel in the original numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential EvaluationRAM GI.Faithful
open GI.Quartic.Large.Linear.Jobs.ChartRAM

variable (aux : Solver)

section

variable {x : EvaluationRAM.Cell} {s : Scales} (h : Admissible x s)
    {m : ℕ} (u : x.N.G →* Perm m) (v : Descent.View x.N u)

abbrev restored :=
  (Lifts.compute (x.sourceAct u) x.node.representation (x.injective u v) x.node.faithful
    x.D.φ x.D.gens).pullAnswer 1 (inner aux h).answer

theorem test_word :
    Pullback.reply (x.sourceAct u) (restored aux h u v) =
      Pullback.reply (x.sourceAct u) (test aux h).answer := by
  have hm := v.size
  subst m
  have e := v.numbered_eq
  subst u
  rfl

end

variable {α : Type} {Γ : Context α} {x : α → EvaluationRAM.Cell} {s : α → Scales}
    {m : α → ℕ} (u : ∀ i, (x i).N.G →* Perm (m i))
    (view : ∀ i, Descent.View (x i).N (u i))

include view in
theorem reply (a : Cells aux) (hm : Num Γ m) (h : Feed Γ x) (r : Roster Γ x)
    (p : Prices Γ x s)
    (gen : PermList Γ (fun i => (x i).D.gens.map ((x i).sourceAct (u i)))) :
    Word Γ (fun i => Pullback.reply ((x i).sourceAct (u i)) (test aux (p.valid i)).answer) := by
  let b := fun i => (x i).node.representation
  let f := fun i => (x i).D.φ
  let g := fun i => (x i).D.gens
  let c := fun i => (inner aux (p.valid i)).answer
  let t := fun i => (x i).sourceAct (u i)
  have q := (p.answer r aux a h).congr fun i => root_answer aux (p.valid i)
  have raw := r.convert.reply c q
  have w := Replies.pullAnswer t b (fun i => (x i).injective (u i) (view i))
    (fun i => (x i).node.faithful) hm r.size f (fun i => (x i).coset) c
    (groupWord t g hm gen) (groupWord (fun i => (b i).comp (f i)) g r.size r.projected) raw
  exact w.congr fun i => test_word aux (p.valid i) (u i) (view i)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
