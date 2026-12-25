module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartRequest

@[expose] public section

/-! # Read a vector operation by its four numerical addresses -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

def atRank {V : Type} (l : List V) (b : ℕ) (f : V → Prop) :=
  ∃ j : Fin l.length, j.val = b ∧ f (l.get j)

theorem readRank {V : α → Type} {l : ∀ i, List (V i)} {b : α → ℕ}
    (n : Num Γ (fun i => (l i).length)) (h : Num Γ b) (f : ∀ i, V i → Prop)
    (r : Num (Γ.bindFin fun i => (l i).length) (fun z => bit (f z.1 ((l z.1).get z.2)))) :
    Num Γ (fun i => bit (atRank (l i) (b i) (f i))) :=
  bit_exists (q := fun i j => j.val = b i ∧ f i ((l i).get j)) n
    (bit_and (bit_eq_num (Num.finIndex Γ _) (h.liftFin _)) r)

def indexed {F I H : Type} [Field F] [Fintype I] (l : List H) (A : H → Matrix I I F)
    (v : List (I → F)) (b c e f : ℕ) (q : Question) :=
  atRank l b fun g => atRank v c fun x => atRank v e fun y =>
    atRank v f fun z => actionTest (A g) x y z q

def atFour (p : Format) (k : ℕ) (a : Presentation) (g : RepresentationOf p k a) :=
  indexed a.rows g.matrix (tuples p.table.rows k)

set_option maxHeartbeats 500000 in
theorem CoordinateTable.opAt (w : CoordinateTable Γ u m d r) {b c e f : α → ℕ}
    (hb : Num Γ b) (hc : Num Γ c) (he : Num Γ e) (hf : Num Γ f) (q : Question) :
    Num Γ (fun i => bit (atFour (u i) (m i) (d i) (r i) (b i) (c i) (e i) (f i) q)) := by
  let n := fun i => (d i).n
  let l := rowCount u m
  let j := fun z : Σ i, Fin (n i) => l z.1
  let k := fun z : Σ i, Fin (j i) => j z.1
  let h := fun z : Σ i, Fin (k i) => k z.1
  have s := w.space
  unfold atFour indexed
  refine readRank (l := fun i => (d i).rows) w.rows.count hb _ ?_
  refine readRank (l := fun z => vectorsOf u m z.1) (s.rows.count.liftFin n) (hc.liftFin n) _ ?_
  refine readRank (l := fun z => vectorsOf u m z.1.1) ((s.rows.count.liftFin n).liftFin j)
    ((he.liftFin n).liftFin j) _ ?_
  refine readRank (l := fun z => vectorsOf u m z.1.1.1) (((s.rows.count.liftFin n).liftFin j).liftFin k)
    (((hf.liftFin n).liftFin j).liftFin k) _ ?_
  exact Grid.actionTest ((((s.lift n).lift j).lift k).lift h)
    (((w.entries.lift j).lift k).lift h) ((((s.lift n).vector).lift k).lift h)
    (((s.lift n).lift j).vector.lift h) (((s.lift n).lift j).lift k).vector q

end GI.LogSquared.Wide.Wire.ModelPlay
end
