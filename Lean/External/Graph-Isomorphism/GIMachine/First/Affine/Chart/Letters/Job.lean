module

public import GIMachine.First.Affine.Chart.Letters.Section
public import GIMachine.First.Affine.Chart.Points
public import GIMachine.First.Direct.Coordinate.Decode

@[expose] public section

/-!
# The letter computer for an affine chart

The seed determines the presentation and the degree bound. The first
program counts the retained profiles, and the second uses the lifted
conjugation of a factor normalizer to compute the full permutation table.
Both operate in the original permutation degree.
-/

namespace GI.RAM.First.Affine.Chart.Letters

open Formula GI.Tables GI.Tables.Fixed

variable (hc : Locate.CandidatesComputer) {a : ℕ}
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    {α : Type} {Γ : Context α} (z : α → Job) (h : Seeded Γ z) (hs : ∀ i, ¬ (z i).Small a)

include hc h in
theorem jobReady : Ready Γ (fun i =>
    Direct.frame (z i).w (z i).hd (aut (z i).d (z i).hd).order (hs i)) :=
  sectionReady hc (fun i => (z i).step.context) (fun i => (z i).w)
    (fun i => (z i).hd) (fun i => (aut (z i).d (z i).hd).order)
    (fun i => Nat.lt_of_not_ge (hs i)) h.data.size h.data.degree h.lower (Seed.givenRoot z h)

include hc h in
theorem sizeWith : Num Γ (fun i => (z i).size aut (hs i)) :=
  (jobReady hc aut z h hs).count

include hc h in
theorem actionWith (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))
    (hf : ∀ i, (z i).w.moved (g i) = (z i).w.T) :
    Scan.Table Γ (fun i => (z i).letters aut (hs i) (g i) (hf i)) :=
  Direct.Coordinate.readable_letters (fun i => (z i).step.context) (fun i => (z i).w)
    (fun i => (z i).hd) (fun i => (aut (z i).d (z i).hd).order) hs
    (jobReady hc aut z h hs) Γ id id (fun _ _ => rfl) g hg hf

include hc in
theorem computerWith : LetterComputer aut where
  size z h hs := sizeWith hc aut z h hs
  action z h hs g hg hf := actionWith hc aut z h hs g hg hf

end GI.RAM.First.Affine.Chart.Letters
