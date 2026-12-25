module

public import GIMachine.Quartic.Affine.Letters.Read
public import GIMachine.Quartic.Affine.Merged.Images
public import GIMachine.Quartic.Affine.Advance.Cover
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Affine.Annihilator.Result
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import Isomorphism.Quartic.Affine.Merged.Pick

@[expose] public section

/-!
# The visible letter-image solver

Each projected permutation determines a lift in the original cover.
Act on the source by this lift and compare the two annihilators.
The kernel condition makes the outcome independent of the lift.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Letters

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover}

theorem test (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (z : ∀ a, (C a).letters.Product)
    (hz : Scan.Table Γ (fun a => Merged.letters (C a) (z a))) :
    Num Γ (fun a => bit (z a ∈ accepted (C a) (v a) (w a))) := by
  have hz' : Scan.Table Γ (fun a => (C a).letters.perm (z a)) :=
    Word.congr hz fun a => congrArg (Codec.permutation _).put (Merged.letters_apply _ _)
  let g := fun a => ((C a).lifts.pick (z a)).val
  have hg := Merged.pick view hc h.degree z hz'
  have hi := (h.evaluate (fun a => (view a).faithful) g hg).1
  have hm := Change.on_vector h g v hi hv
  apply (Annihilator.equal h (fun a => (M a).action.act (g a) (v a)) w hm hw).congr
  intro a
  exact congrArg bit (propext ((M a).projective_mem (v a) (w a) (g a)).symm)

variable {b : α → ℕ}

omit [∀ a, DecidableEq (P a)] in
theorem enumerate (hc : Principal.Covered Γ u C) (hb : Num Γ b)
    (limit : ∀ a, (C a).count.factorial ≤ b a) :
    PermList Γ (fun a => (listing (C a).input.generators).map (Merged.letters (C a))) := by
  have hs : PermList Γ (fun a => (C a).input.generators.map (Merged.letters (C a))) := by
    apply Word.congr hc.letters
    intro a
    apply congrArg (Codec.permutation (C a).count).list.put
    exact List.map_congr_left (fun z _ => (Merged.letters_apply (C a) z).symm)
  exact read (G := fun a => (C a).letters.Product) (n := fun a => (C a).count)
    (fun a => Merged.letters (C a)) (fun a => (C a).input.generators)
    hc.count (fun a => Merged.faithful (C a)) hs hb limit

set_option maxHeartbeats 500000 in
theorem scan (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (l : ∀ a, List (C a).letters.Product)
    (hl : PermList Γ (fun a => (l a).map (Merged.letters (C a)))) :
    Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit ((l z.1).get z.2 ∈ accepted (C z.1) (v z.1) (w z.1))) := by
  let k := fun a => (l a).length
  have hz := @Atom.Probe.entries α Γ (fun a => (C a).count)
    (fun a => (C a).letters.Product) l (fun a => Merged.letters (C a)) hl hc.count
  exact @test (Σ a, Fin (k a)) (Γ.bindFin k) (fun z => p z.1) (fun z => d z.1)
    (fun z => m z.1) (fun z => inferInstanceAs (Fact (p z.1).Prime)) (fun z => P z.1)
    (fun z => inferInstanceAs (Fintype (P z.1))) (fun z => inferInstanceAs (DecidableEq (P z.1)))
    (fun z => M z.1) (fun z => u z.1) (fun z => x z.1) (fun z => C z.1)
    (h.liftFin k) (fun z => view z.1) (hc.liftFin k)
    (fun z => v z.1) (fun z => w z.1) (hv.liftFin k) (hw.liftFin k)
    (fun z => (l z.1).get z.2) hz

theorem visible : Merged.Visible images := by
  intro α Γ p d m _ P _ _ M u x C b h view hc v w hv hw hb limit
  let l := fun a => listing (C a).input.generators
  have hl := enumerate (M := M) (u := u) (C := C) hc hb limit
  have hs := scan (M := M) (u := u) (C := C) h view hc v w hv hw l hl
  exact merge (G := fun a => (C a).letters.Product) (n := fun a => (C a).count)
    (fun a => Merged.letters (C a)) l
    (fun a => accepted (C a) (v a) (w a)) hc.count hl hs

end GI.RAM.First.Quartic.Inflation.Affine.Letters
