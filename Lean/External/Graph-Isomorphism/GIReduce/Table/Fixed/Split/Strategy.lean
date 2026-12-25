module

public import GIReduce.Table.Fixed.Split.Price
public import GIReduce.Table.Fixed.Estimates.Affine
public import GIReduce.Table.Primitive.Strategy

@[expose] public section

/-!
# A graph strategy from normal splitting and nonabelian merges

The minimal-normal and affine multiplicity bounds are internal. Among the
structural estimates only the abelian mass of an affine primitive image
is required, and only along the computed chain. Ordinary faithful
intersection services remain the same.
-/

namespace GI.Tables.Fixed

theorem Affine.narrow {d k : ℕ} (A : Affine d k) : A.MultiplicityBound :=
  fun x F h => affine_narrow x (A.series x F h) F.U F.minimal.nontrivial h

namespace Splitter

variable {d k : ℕ} {r : Rates} (D : Splitter d k) (M : Merge r d) (hd : 1 ≤ d)

def primitive : PrimitiveService (Fixed.rates (rates r)) d k :=
  Socle.primitive D.finder (D.affine r) (M.widen (cost r)) hd

theorem primitive_correct (hm : M.Correct) : (D.primitive M hd).Correct :=
  Socle.primitive_correct _ _ _ _ (M.correct_widen _ hm)

theorem primitive_priced (hp : D.Priced r) (ha : (D.affine r).AbelianBound) (hm : M.Priced) :
    (D.primitive M hd).Priced :=
  Socle.primitive_priced _ _ _ _ (D.finder_price r hp) (D.affine_price r hp ha)
    ha (D.affine r).narrow (M.priced_widen _ hm)

end Splitter

end GI.Tables.Fixed

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity imageExponent : ℕ)
    (splitter : ∀ d, 5 ≤ d → Fixed.Splitter d imageExponent)
    (merge : ∀ d, 5 ≤ d → Fixed.Merge r d)
    (services : ∀ d, 5 ≤ d → Services p d)
    (splitPrice : ∀ d hd, (splitter d hd).Priced r)
    (abelianBound : ∀ d hd, ((splitter d hd).affine r).AbelianBound)
    (mergeCorrect : ∀ d hd, (merge d hd).Correct)
    (mergePriced : ∀ d hd, (merge d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfSplit : Graph.Strategy :=
  strategyOfPrimitive p (Fixed.rates (Fixed.Splitter.rates r)) multiplicity imageExponent
    (fun d hd => (splitter d hd).primitive (merge d hd) (by omega)) services
    (fun d hd => Fixed.Splitter.primitive_correct _ _ _ (mergeCorrect d hd))
    (fun d hd => Fixed.Splitter.primitive_priced _ _ _ (splitPrice d hd)
      (abelianBound d hd) (mergePriced d hd)) serviceCorrect servicePriced

theorem payload_of_split :
    let M := strategyOfSplit p r multiplicity imageExponent splitter merge services
      splitPrice abelianBound mergeCorrect mergePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
