module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Orbit

@[expose] public section

/-!
# Choosing the first successful representative and writing its stabilizer
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer

abbrev test (t : Task) (x y : t.N.X) (g : t.N.L) := decide ((ρ t).act x g = y)
abbrev hit (t : Task) (x y : t.N.X) := (reps t x).find? (test t x y)

namespace Input

variable {x y : ∀ i, (a i).N.X} (h : Input Γ a) (v : VisiblePoint Γ a x)

include h v

variable (w : VisiblePoint Γ a y)
include w

theorem tested :
    Num (Γ.bindFin (fun i => (reps (a i) (x i)).length))
      (fun z => bit (test (a z.1) (x z.1) (y z.1) ((reps (a z.1) (x z.1)).get z.2) = true)) := by
  let n := fun i => (reps (a i) (x i)).length
  have hv : VisiblePoint (Γ.bindFin n) (a ∘ Sigma.fst) (fun z => x z.1) := v.liftFin n
  have k := h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
  have g := Atom.Probe.entries (f := fun i => (a i).act) (l := fun i => reps (a i) (x i))
    (h.orbit v) h.masks.width
  have r := k.move hv (fun z => (reps (a z.1) (x z.1)).get z.2) g
  apply (bit_eq_num r (w.liftFin n)).congr
  intro z
  simp only [Function.comp_apply,Fin.val_inj,Equiv.apply_eq_iff_eq,test,decide_eq_true_eq]

theorem located (g : ∀ i, (a i).N.L) (e : ∀ i, hit (a i) (x i) (y i) = some (g i)) :
    Scan.Table Γ (fun i => (a i).act (g i)) := by
  let l := fun i => reps (a i) (x i)
  have n := Atom.Probe.count (f := fun i => (a i).act) (l := l) (h.orbit v)
  obtain ⟨j,hj,hg⟩ := find_some (l := l) (q := fun i => test (a i) (x i) (y i))
    n (h.tested v w) e
  have t := Atom.Probe.get (l := l) (f := fun i => (a i).act) (h.orbit v)
    h.masks.width (i := j) hj
  exact Word.congr t fun i =>
    congrArg (Codec.permutation _).put (congrArg (a i).act (hg i))

theorem pointResult :
    Returned Γ a (fun i => point (ρ (a i)) (a i).N.R.actual (x i) (y i)) := by
  let P := fun i => hit (a i) (x i) (y i) = none
  have n := Atom.Probe.count (f := fun i => (a i).act)
    (l := fun i => reps (a i) (x i)) (h.orbit v)
  apply cases_word (P := P) (find_none (q := fun i => test (a i) (x i) (y i))
    (l := fun i => reps (a i) (x i)) n (h.tested v w))
  · apply (Word.bit _ false).congr
    intro j
    dsimp only [point]
    rw [show (reps (a j.val) (x j.val)).find? (test (a j.val) (x j.val) (y j.val)) = none
      from j.property]
    rfl
  let e := @Subtype.val α (fun i => ¬ P i)
  choose g good using fun i : {i // ¬ P i} => Option.ne_none_iff_exists'.mp i.property
  have got := (h.reindex e).located (x := fun i => x (e i)) (y := fun i => y (e i))
    (v.reindex e) (w.reindex e) g good
  apply ((Word.bit _ true).append (Word.append ((h.fixed v).reindex e) got)).congr
  intro j
  dsimp only [point]
  rw [show (reps (a j.val) (x j.val)).find? (test (a j.val) (x j.val) (y j.val)) = some (g j)
    from good j]
  rfl

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
