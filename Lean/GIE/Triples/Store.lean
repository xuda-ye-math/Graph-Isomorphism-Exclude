module

public import GIE.Triples.Move
public import GIE.Saturation.Compute

@[expose] public section

/-! # Flat polynomial tables for three-dimensional refinement -/

noncomputable section
namespace GIE.Triples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
variable {A : ∀ i, Cut (n i)} {c : ∀ i, Dye (n i)} {w v : ∀ i, Site (n i)} {j : α → ℕ}

abbrev count (r : ℕ) := r * (r*r)

def address (r : ℕ) : Site r ≃ Fin (count r) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def table {r} (c : Dye r) :=
  Arrays.code (fun i => Codec.nat.put (c ((address r).symm i)))

theorem table_size {r} (A : Cut r) (j : ℕ) :
    (table (series A j)).length ≤ extent (count r) (width r) :=
  Arrays.size (a := fun i => Codec.nat.put (series A j ((address r).symm i)))
    fun _ => by rw [Codec.nat_length]; exact series_bound _ _ _

theorem count_num (h : Num Γ n) : Num Γ (fun i => count (n i)) := h.mul (h.mul h)

theorem width_num (h : Num Γ n) : Num Γ (fun i => width (n i)) :=
  (count_num h).add (.const _ 1)

theorem span_num (h : Num Γ n) : Num Γ (fun i => span (n i)) :=
  (Num.const _ 7).add (count_num (width_num h))

structure At (Γ : Context α) {n : α → ℕ} (w : ∀ i, Site (n i)) : Prop where
  x : Num Γ (fun i => (w i).1.val)
  y : Num Γ (fun i => (w i).2.1.val)
  z : Num Γ (fun i => (w i).2.2.val)

theorem At.lift (h : At Γ w) (m : α → ℕ) : At (Γ.bindFin m) (fun z => w z.1) :=
  ⟨h.x.liftFin m,h.y.liftFin m,h.z.liftFin m⟩

theorem At.coords (hn : Num Γ n) :
    At (Γ.bindFin (fun i => count (n i))) (n := fun z => n z.1)
      (fun z => (address (n z.1)).symm z.2) := by
  let b i := count (n i)
  have a := hn.liftFin b
  obtain ⟨s,d⟩ := digits (m := fun z : Pos b => n z.1)
    (n := fun z : Pos b => n z.1*n z.1) (j := Sigma.snd) (a.mul a) (Num.finIndex Γ b)
  obtain ⟨u,v⟩ := digits (m := fun z : Pos b => n z.1)
    (n := fun z : Pos b => n z.1) (j := fun z => z.2.modNat) a d
  exact ⟨s,u,v⟩

def Look (Γ : Context α) {n : α → ℕ} (c : ∀ i, Dye (n i)) :=
  View Γ (fun i z => Codec.nat.put (c i ((address (n i)).symm z)))

theorem Look.lift (h : Look Γ c) (m : α → ℕ) :
    Look (Γ.bindFin m) (fun z => c z.1) := View.lift h m

theorem Look.get (h : Look Γ c) (hn : Num Γ n) (s : At Γ w) :
    Num Γ (fun i => c i (w i)) :=
  (View.get h (j := fun i => address (n i) (w i))
    ((s.z.add (hn.mul s.y)).add ((hn.mul hn).mul s.x))).headField.congr fun i =>
      by simpa using field_zero (c i (w i)) []

end GIE.Triples
