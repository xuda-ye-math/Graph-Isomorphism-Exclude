module

public import GIMachine.Quartic.Affine.Merged.Representatives
public import GIMachine.Quartic.Affine.Merged.Merge
public import GIMachine.Quartic.Affine.Advance.Cover
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import Isomorphism.Quartic.Affine.Merged.Pull

@[expose] public section

/-!
# Ordered projective transport from the image procedure

Each representative changes the target by its inverse. The local
answer is pulled back to the generated subgroup, multiplied on the
right by the representative and emitted into the merger stream.
The same calculation works for either ordered image algorithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.Vector.Affine.Frame (Images)

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ}

theorem branch (A : Images) {bound : ℕ → ℕ} (solve : VisibleAt A bound)
    (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (hb : Num Γ b)
    (hf : ∀ a, bound (C a).count ≤ b a)
    (r : ∀ a, (M a).G) (hr : Scan.Table Γ (fun a => u a (r a))) :
    Word Γ (fun a => Solvable.reply (u a) (translated A (C a) (v a) (w a) (r a))) := by
  let g := fun a => (r a)⁻¹
  let y := fun a => (M a).action.act (g a) (w a)
  have hg : Scan.Table Γ (fun a => u a (g a)) :=
    Word.congr (hr.inv h.degree) (fun a =>
      congrArg (Codec.permutation _).put (map_inv (u a) (r a)).symm)
  have ht := (h.evaluate (fun a => (view a).faithful) g hg).1
  have hy := Change.on_vector h g w ht hw
  have hz := solve h view hc v y hv hy hb hf
  have hl := lift view hc h.degree (fun a => A.run (C a) (v a) (y a)) hz
  exact Solvable.shift u (fun a => (C a).H.subtype) r
    (fun a => A.answer (C a) (v a) (y a)) h.degree hr hl

set_option maxHeartbeats 650000 in
theorem batch (A : Images) {bound : ℕ → ℕ} (solve : VisibleAt A bound)
    (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (hb : Num Γ b)
    (hf : ∀ a, bound (C a).count ≤ b a) (rs : ∀ a, List (M a).G)
    (hr : PermList Γ (fun a => (rs a).map (u a))) :
    Word (Γ.bindFin fun a => (rs a).length)
      (fun z => Solvable.reply (u z.1) (translated A (C z.1) (v z.1) (w z.1)
        ((rs z.1).get z.2))) := by
  let n := fun a => (rs a).length
  have hg := Atom.Probe.entries (l := rs) (f := fun a => u a) hr h.degree
  exact branch A (bound := bound) solve (Γ := Γ.bindFin n) (M := fun z => M z.1)
    (C := fun z => C z.1) (u := fun z => u z.1) (x := fun z => x z.1)
    (b := fun z => b z.1) (h.liftFin n) (fun z => view z.1)
    (hc.liftFin n) (fun z => v z.1) (fun z => w z.1) (hv.liftFin n) (hw.liftFin n)
    (hb.liftFin n) (fun z => hf z.1) (fun z => (rs z.1).get z.2) hg

set_option maxHeartbeats 480000 in
theorem compute (A : Images) {bound : ℕ → ℕ} (solve : VisibleAt A bound)
    (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (hb : Num Γ b)
    (hi : ∀ a, (C a).index ≤ b a) (hf : ∀ a, bound (C a).count ≤ b a) :
    Word Γ (fun a => Solvable.reply (u a) (A.merged (C a) (v a) (w a))) := by
  have hr := representatives h view hc hb hi
  have hn := Atom.Probe.count (l := fun a => (C a).representatives) (f := fun a => u a) hr
  exact merge (C := C) A view v w h.degree hn
    (batch A solve h view hc v w hv hw hb hf (fun a => (C a).representatives) hr)

theorem alternative (A : Images) (solve : Visible A)
    (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (hb : Num Γ b)
    (hi : ∀ a, (C a).index ≤ b a)
    (hf : ∀ a, (C a).count.factorial ≤ b a) :
    Word Γ (fun a => Solvable.reply (u a) (A.merged (C a) (v a) (w a))) :=
  compute A (bound := Nat.factorial) solve h view hc v w hv hw hb hi hf

theorem word (solve : ImageSolver)
    (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (hb : Num Γ b)
    (hi : ∀ a, (C a).index * (GI.Vector.Affine.Frame.LetterCover.cap (C a).count + 1) ≤ b a) :
    Word Γ (fun a => Solvable.reply (u a) ((C a).merged (v a) (w a)).answer) := by
  let bound := GI.Vector.Affine.Frame.LetterCover.cap
  have he : VisibleAt Images.original bound := solve
  have hi' : ∀ a, (C a).index ≤ b a := fun a =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hi a)
  have hf (a) : bound (C a).count ≤ b a := by
    have ht : 0 < (C a).index := by
      rw [(C a).index_eq]
      have : Finite (M a).G := Finite.of_injective _ (view a).faithful
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ ht).trans (hi a))
  apply (compute Images.original he h view hc v w hv hw hb hi' hf).congr
  intro a
  exact congrArg (Solvable.reply (u a)) (Images.original_eq (C a) (v a) (w a))

end GI.RAM.First.Quartic.Inflation.Affine.Merged
