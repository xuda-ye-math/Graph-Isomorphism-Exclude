module

public import Isomorphism.First.Enumeration.Mixed.Evaluation.Answer

@[expose] public section

/-!
# The weighted evaluation test in the coordinates of the subgroup
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer GI.Primitive
open GI.Position.Batches.Mixed.Vector.Enumeration


open GI.Faithful ShortRead GI.Quartic.Large.Linear.Jobs.ChartRAM

namespace Admissible

variable {x : Cell} {s : Scales} (h : Admissible x s)
    {m : ℕ} (u : x.N.G →* Perm m) (v : Descent.View x.N u)

abbrev test := x.D.enumerationTest x.e s x.positive h.degree h.count h.depth h.gamma
  x.source x.target

abbrev restore :=
  (Lifts.compute (x.sourceAct u) x.node.representation (x.injective u v) x.node.faithful
    x.D.φ x.D.gens).pullAnswer 1 h.inner.answer

theorem exact :
    Pullback.reply (x.sourceAct u) (h.restore u v) =
      Pullback.reply (x.sourceAct u) h.test.answer := by
  have h := v.size
  subst m
  have e := v.numbered_eq
  subst u
  rfl

end Admissible

theorem groupWord {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    {m : α → ℕ} (u : ∀ i, G i →* Perm (m i)) (gs : ∀ i, List (G i))
    (hm : Num Γ m) (hp : PermList Γ (fun i => (gs i).map (u i))) :
    Word Γ (fun i => Pullback.coset (u i) ⟨gs i,1⟩) := by
  have hid : Scan.Table Γ (fun i => u i 1) :=
    Word.congr (Scan.Table.identity hm)
      (fun i => congrArg (Codec.permutation _).put (map_one (u i)).symm)
  exact Word.append hp hid

variable {α : Type} {Γ : Context α} {x : α → Cell} {s : α → Scales}
    {m : α → ℕ} (u : ∀ i, (x i).N.G →* Perm (m i))
    (view : ∀ i, Descent.View (x i).N (u i))

include view in
theorem enumerationSolve (hm : Num Γ m) (h : Feed Γ x) (r : Roster Γ x)
    (p : EnumerationPrices Γ x s)
    (gen : PermList Γ (fun i => (x i).D.gens.map ((x i).sourceAct (u i)))) :
    Word Γ (fun i => Pullback.reply ((x i).sourceAct (u i)) (p.valid i).test.answer) := by
  let a := fun i => (x i).sourceAct (u i)
  let b := fun i => (x i).node.representation
  let f := fun i => (x i).D.φ
  let g := fun i => (x i).D.gens
  let c := fun i => (p.valid i).inner.answer
  have raw := r.convert.reply c (p.answer h r)
  have w := Replies.pullAnswer a b (fun i => (x i).injective (u i) (view i))
    (fun i => (x i).node.faithful) hm r.size f (fun i => (x i).coset) c
    (groupWord a g hm gen) (groupWord (fun i => (b i).comp (f i)) g r.size r.projected) raw
  exact w.congr fun i => (p.valid i).exact (u i) (view i)
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM
