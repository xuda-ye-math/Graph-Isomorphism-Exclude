module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Pull

@[expose] public section

/-!
# The physical transporter for the original projective line test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Faithful ShortRead GI.Quartic.Large.Linear.Jobs.ChartRAM

private theorem coset {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {m : α → ℕ} (u : ∀ i, G i →* Perm (m i)) (gs : ∀ i, List (G i))
    (hm : Num Γ m) (hp : PermList Γ (fun i => (gs i).map (u i))) :
    Word Γ (fun i => Pullback.coset (u i) ⟨gs i,1⟩) := by
  have id : Scan.Table Γ (fun i => u i 1) :=
    Word.congr (Scan.Table.identity hm)
      (fun i => congrArg (Codec.permutation _).put (map_one (u i)).symm)
  exact Word.append hp id

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}
variable {m : α → ℕ} (u : ∀ i, (x i).N.G →* Perm (m i))
    (view : ∀ i, Descent.View (x i).N (u i))

include view in
theorem solve (hm : Num Γ m) (h : Feed Γ x) (r : Roster Γ x) (p : Prices Γ x)
    (gen : PermList Γ (fun i => (x i).D.gens.map ((x i).sourceAct (u i)))) :
    Word Γ (fun i => Solvable.reply ((x i).restricted (u i))
      ((x i).localAnswer (p.good i))) := by
  let a := fun i => (x i).sourceAct (u i)
  let b := fun i => (x i).node.representation
  let f := fun i => (x i).D.φ
  let g := fun i => (x i).D.gens
  let c := fun i => ((x i).underlying (p.good i)).answer
  have raw := r.convert.reply c (h.answer r p)
  have w := Replies.pullAnswer a b (fun i => (x i).injective (u i) (view i))
    (fun i => (x i).node.faithful) hm r.size f (fun i => (x i).coset) c
    (coset a g hm gen) (coset (fun i => (b i).comp (f i)) g r.size r.projected) raw
  exact w.congr fun i => (x i).exact (u i) (view i) (p.bound i) (p.gamma i)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

