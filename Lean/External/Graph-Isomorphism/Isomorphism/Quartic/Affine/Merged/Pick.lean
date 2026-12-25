module

public import GIMachine.Quartic.Affine.Merged.Lifts
public import Isomorphism.First.Alternative.Short.Pullback.Lifts

@[expose] public section

/-!
# Evaluating a chosen letter product on the original cover

The two lists in the packet describe the two coordinates of the paired
sifting problem in the same order. Lifting a visible letter permutation
therefore recovers the precise preimage chosen by the semantic algorithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.RAM.ShortRead

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ}

omit [∀ a, DecidableEq (P a)] in
theorem source (hc : Principal.Covered Γ u C) :
    PermList Γ (fun a => (members (C a)).map ((u a).comp (C a).H.subtype)) :=
  Word.congr hc.gens fun a => congrArg (Codec.permutation _).list.put
    (source_list (C a) (u a)).symm

omit [∀ a, DecidableEq (P a)] in
theorem target (hc : Principal.Covered Γ u C) :
    PermList Γ (fun a => (members (C a)).map ((letters (C a)).comp (C a).project)) :=
  Word.congr hc.letters fun a => congrArg (Codec.permutation _).list.put
    (image_list (C a)).symm

theorem pick (view : ∀ a, Descent.View (M a) (u a)) (hc : Principal.Covered Γ u C)
    (hm : Num Γ m) (z : ∀ a, (C a).letters.Product)
    (hz : Scan.Table Γ (fun a => (C a).letters.perm (z a))) :
    Scan.Table Γ (fun a => u a ((C a).lifts.pick (z a)).val) := by
  have hv : Scan.Table Γ (fun a => letters (C a) (z a)) :=
    Word.congr hz fun a => congrArg (Codec.permutation _).put (letters_apply _ _).symm
  have hp := Pullback.preimage (G := fun a => (C a).H) (H := fun a => (C a).letters.Product)
    (fun a => (u a).comp (C a).H.subtype) (fun a => letters (C a))
    (fun a => (view a).faithful.comp (C a).H.subtype_injective) (fun a => faithful (C a))
    (fun a => (C a).project) (fun a => members (C a)) hm hc.count (source hc) (target hc) z hv
  exact Word.congr hp fun a => congrArg
    (fun R : Lifts (C a).project (listGroup (members (C a))) =>
      (Codec.permutation (m a)).put (u a (R.pick (z a)).val))
    (lifts_eq (C a) (view a))

end GI.RAM.First.Quartic.Inflation.Affine.Merged
