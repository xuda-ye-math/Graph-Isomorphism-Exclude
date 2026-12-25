module

public import GIE.Orbits.Orbit

@[expose] public section

/-! # Capped search using generator images and tuple comparisons -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.RAM.First.Affine.Chart
open GIE.Tuples (Tuple rename)
variable {u : α → ℕ}

theorem tuple_eq {x y : ∀ i, Tuple (k i) (u i)} (hu : Num Γ u) (hk : Num Γ k)
    (a : Word Γ (fun i => Tuples.arg (x i))) (b : Word Γ (fun i => Tuples.arg (y i))) :
    Truth Γ (fun i => x i = y i) := by
  have p := Tuples.tuple_word (x := x) hu hk a
  have q := Tuples.tuple_word (x := y) hu hk b
  exact Truth.iff (Nested.equal_name p q) fun _ => Tuples.injective.eq_iff

namespace Probe

structure Visible (Γ : Context α) {e : α → Gap} (r : ∀ i, Probe (e i)) : Prop where
  degree : Num Γ (fun i => (r i).u)
  width : Num Γ (fun i => (r i).k)
  cap : Num Γ (fun i => (r i).cap)
  images : Images (e := e) Γ (fun i => (r i).a)
  seed : Word Γ (fun i => Tuples.arg (r i).x)

namespace Visible

variable {r : ∀ i, Probe (e i)} (v : Visible Γ r)
include v

theorem lift (m : α → ℕ) : Visible (e := fun y => e y.1) (Γ.bindFin m) (fun y => r y.1) :=
  ⟨v.degree.liftFin m,v.width.liftFin m,v.cap.liftFin m,v.images.liftFin m,v.seed.liftFin m⟩

theorem reached (w : Given Γ e) (g : ∀ i, (e i).R) (h : Scan.Table Γ (fun i => (g i).val)) :
    Word Γ (fun i => Tuples.arg ((r i).action.act (r i).x (g i))) :=
  Tuples.renamed (x := fun i => (r i).x) ((w.evaluate v.degree v.images g h).inv v.degree) v.seed

theorem reps (w : Given Γ e) :
    PermList Γ (fun i => (r i).reps.map (e i).R.subtype) := by
  apply Seed.limited_word (fun i => (r i).action) (fun i => (r i).x)
    (fun i => (e i).R.subtype) (fun i => (e i).target) w.degree v.cap v.cap
    (Word.congr w.theta fun i => by simp only [target_val])
  intro β Δ a b h g l hg hl
  have m : Given Δ (fun y => e (a y)) :=
    ⟨w.degree.pull a b h,Word.pull w.theta a b h,Word.pull w.group a b h⟩
  have z : Visible (e := fun y => e (a y)) Δ (fun y => r (a y)) :=
    ⟨v.degree.pull a b h,v.width.pull a b h,v.cap.pull a b h,
      Word.pull v.images a b h,v.seed.pull a b h⟩
  exact tuple_eq (x := fun y => (r (a y)).action.act (r (a y)).x (g y))
    (y := fun y => (r (a y)).action.act (r (a y)).x (l y)) z.degree z.width
    (z.reached m g hg) (z.reached m l hl)

theorem shown (w : Given Γ e) : Shown (l := fun i => (e i).group) Γ (fun i => (r i).stamp) := by
  let m i := (r i).reps.length
  have l := v.reps w
  have n : Num Γ m := l.count.congr (fun _ => List.length_map _)
  have h := mapped_entry (fun i => (r i).reps) (fun i => (e i).R.subtype) l w.degree
  have p := (v.lift m).reached (w.lift m) (fun y => (r y.1).reps.get y.2) h
  have t := Wire.Records.tabulate (A := fun i => Tuple (r i).k (r i).u)
    (f := fun _ => Tuples.arg) (fun i j => (r i).action.act (r i).x ((r i).reps.get j)) n p
  refine ⟨v.degree,v.width,v.images,Word.congr t fun i => ?_⟩
  simp only [stamp,orbit,← List.ofFn_eq_map]
  exact congrArg (records Tuples.arg) ((List.map_ofFn (f := (r i).reps.get) (g := (r i).action.act (r i).x)).symm.trans
    (congrArg (List.map _) (List.ofFn_get _)))

end Visible
end Probe

end GIE.Descent.Gap
