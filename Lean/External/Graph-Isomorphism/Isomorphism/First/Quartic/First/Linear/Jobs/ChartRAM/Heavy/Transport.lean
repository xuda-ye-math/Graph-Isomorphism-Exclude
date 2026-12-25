module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Move

@[expose] public section

/-!
# Computing the letter inside the target factor

Transport the target table along the conjugated source generators.
Lifting the sampled elements through its original faithful action now
gives the same samples in the target action. Comparing membership
on every entry identifies the transported letter.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful



namespace PassData

variable {α β : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F D : ∀ i, BoardAt (v i)} {m : α → ℕ}
    {u : ∀ i, Board.Pass (F i) (D i)} {g : ∀ i, Perm (v i).n}
    (h : PassData Γ v F D u g m)

    (a : ∀ i, (F i).Index) (ha : Num Γ (fun i => (a i).val))

include h ha

theorem samples :
    PermList Γ (fun i => (catalogue (v i) (F i) (h.src.bound i) (a i)).samples.map
      (fun t => (Affine.Height.target ((D i).factors.item ((u i).move (a i)))).act
        ((u i).iso (a i) t))) := by
  let b := fun i => (u i).move (a i)
  let y := fun i => Affine.Height.target ((F i).factors.item (a i))
  have e := h.dst.projection b (h.move a ha)
  have hm := h.mapped _ h.src.generators
  have ht := e.transfer (fun i => (D i).generated) h.dst.degree h.dst.generators
    (fun i => transported (v i) (u i) (F i).gens) hm
  have z := h.src.data a ha
  exact Atom.Lift.transfer (G := fun i => (F i).Atom (a i))
    (fun i => (y i).act) (fun i => moved (v i) (u i) (a i)) (fun i => (y i).faithful)
    (fun i => (F i).atomGens (a i)) (fun i => (catalogue (v i) (F i) (h.src.bound i) (a i)).samples)
    (fun i => (F i).atom_generated (a i)) z.length e.degree z.gens
    (Word.congr ht (fun i =>
      congrArg (Codec.permutation _).list.put (moved_map (v i) (u i) (a i)).symm))
    z.samples

theorem letter (k : ∀ i, ((F i).alphabet (a i)).Index) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (((u i).shift ⟨a i,k i⟩).2).val) :=
  (h.src.data a ha).transport
    (h.dst.data (fun i => (u i).move (a i)) (h.move a ha))
    (fun i => (u i).iso (a i)) (h.samples a ha) k hk

end PassData
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

