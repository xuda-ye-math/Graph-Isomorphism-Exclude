module

public import GIE.Hypergraph.Size
public import GIMachine.First.Quartic.Projection.Listed.Spread.Masks

@[expose] public section

/-!
# From binary incidence rows to ordered vertex lists

Each edge occurrence contributes one bit per vertex, in vertex order.
Both the number of occurrences and the lengths of the rows are framed.
In particular, when there are no vertices the input still distinguishes
any two different multiplicities of the empty edge.
-/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.RAM.First.Quartic.LabelScheme GI.RAM.QuarticProjection.Listed
open GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Wire

theorem row_bits {n : ℕ} (e : Finset (Fin n)) :
    mask e = List.ofFn fun j => decide (j ∈ e) := rfl

def Side.matrix (x : Side) := Codec.nat.put x.n ++ records mask x.X

def incidence (q : Instance) := pair q.1.matrix q.2.matrix

theorem decodeRow {α : Type} {Γ : Context α} {n : α → ℕ}
    {E : ∀ i, Finset (Fin (n i))} (h : Word Γ (fun i => mask (E i))) :
    Word Γ (fun i => roster (E i)) :=
  Spread.decode (Γ := Γ) (q := n) (I := E) h

theorem decodeRows {α : Type} {Γ : Context α} {n : α → ℕ} {X : ∀ i, Edges (n i)}
    (h : Wire.Records Γ (fun _ => mask) X) :
    Wire.Records Γ (fun _ => roster) X :=
  Wire.Records.build (l := X) (f := fun _ => roster) h.count
    (decodeRow (Γ := Γ.bindFin (fun i => (X i).length)) (n := fun z => n z.1)
      (E := fun z => (X z.1).get z.2) h.entries)

theorem readMatrix {α : Type} {Γ : Context α} {x : α → Side}
    (h : Word Γ (fun i => (x i).matrix)) : Word Γ (fun i => (x i).word) := by
  have split : Num Γ (fun i => (x i).n) ∧
      Wire.Records Γ (fun _ => mask) (fun i => (x i).X) := readNat h
  exact split.1.put.append (decodeRows split.2)

theorem readIncidence : Transform incidence input := by
  intro α Γ e w
  obtain ⟨u,v⟩ := readPair w
  exact writePair (readMatrix (x := fun i => (e i).1) u)
    (readMatrix (x := fun i => (e i).2) v)

theorem matrix_size (x : Side) :
    x.matrix.length = x.n+1+(x.X.length+1+x.X.length*(2*x.n+1)) := by
  rw [Side.matrix,List.length_append,Codec.nat_length,records_length]
  simp only [row_bits,List.length_ofFn,List.map_const',List.sum_replicate_nat]

theorem matrix_paid {x : Instance → Side} (hv : ∀ q, (x q).n ≤ parameter q)
    (hm : ∀ q, (x q).X.length ≤ occurrences q) :
    Paid occurrences parameter (fun q => (x q).matrix.length) := by
  have v : Paid occurrences parameter (fun q => (x q).n) :=
    (Paid.scale _ _).mono fun q =>
      (hv q).trans ((Nat.le_add_right _ 2).trans (Scales.mk _).degree_le_P)
  have m : Paid occurrences parameter (fun q => (x q).X.length) :=
    (Paid.input _ _).mono hm
  have a := Paid.const occurrences parameter 1
  exact ((v.add a).add ((m.add a).add
    (m.mul (((Paid.const _ _ 2).mul v).add a)))).mono (fun q => (matrix_size (x q)).le)

theorem incidence_paid : Paid occurrences parameter (fun q => (incidence q).length) := by
  have a := matrix_paid (x := Prod.fst)
    (fun _ => (le_max_left ..).trans (le_max_right ..)) (fun _ => le_max_left ..)
  have b := matrix_paid (x := Prod.snd)
    (fun _ => (le_max_right ..).trans (le_max_right ..)) (fun _ => le_max_right ..)
  exact ((((Paid.const _ _ 2).mul a).add (.const _ _ 1)).add b).mono fun q =>
    (pair_length q.1.matrix q.2.matrix).le

end GIE.Hypergraph
