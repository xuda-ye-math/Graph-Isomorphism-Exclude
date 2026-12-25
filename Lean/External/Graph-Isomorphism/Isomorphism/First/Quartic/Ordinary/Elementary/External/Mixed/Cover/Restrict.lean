module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Kept

@[expose] public section

/-!
# Restricting the color data by an ordered injection
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

abbrev flagged (a : Task) (j : Fin (board a).n) : Prop :=
  a.N.A.letter (a.N.A.color ((board a).slot j)) = true

abbrev aligned (a : Task) (j k : Fin (board a).n) : Prop :=
  a.N.A.color ((board a).slot k) = a.N.A.color ((board a).slot j)

theorem Colors.select (h : Colors Γ a) {b : α → Task}
    (f : ∀ i, Fin (board (b i)).n ↪ Fin (board (a i)).n)
    (s : EqualizerRAM.Slots Γ f)
    (hl : ∀ i j, flagged (b i) j ↔ flagged (a i) (f i j))
    (hc : ∀ i j k, aligned (b i) j k ↔ aligned (a i) (f i j) (f i k)) :
    Colors Γ b := by
  let m := fun i => (board (b i)).n
  let n := fun z : Σ i, Fin (m i) => m z.1
  have u := (s.liftFin m).image (j := Sigma.snd) (Num.finIndex Γ m)
  apply colors s.count
  · exact ((h.liftFin m).letter (fun z => f z.1 z.2) u).congr
      fun z => congrArg bit (propext (hl _ _).symm)
  apply Shown.make (Γ := Γ.bindFin m) (A := fun z => board (b z.1))
    (I := fun z => fiber (b z.1) z.2) (s.count.liftFin m)
  have v := ((s.liftFin m).liftFin n).image (j := Sigma.snd) (Num.finIndex _ n)
  have equal := ((h.liftFin m).liftFin n).same
    (fun z => f z.1.1 z.1.2) (fun z => f z.1.1 z.2) (u.liftFin n) v
  exact equal.congr fun z => congrArg bit (propext
    (((b z.1.1).N.A.mem_fiber _ _).trans (hc z.1.1 z.1.2 z.2)).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

