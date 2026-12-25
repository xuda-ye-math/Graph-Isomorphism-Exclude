module

public import GIE.Descent.Lookup

@[expose] public section

/-! # Presentations of certificates and charged evaluation of local elements -/

noncomputable section
namespace GIE.Descent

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
variable {X Y : ∀ i, List (Row (b i))} {l : ∀ i, List (Map (b i))}
  {f g : ∀ i, Map (b i)} {j : ∀ i, Slot (X i)} {s : ∀ i, Stamp (listGroup (l i))}

def acting {v : ℕ} (l : List (Map v)) := (Hypergraph.symmetric v).restrict l

theorem present (hb : Num Γ b) (a : PermList Γ l) :
    Present Γ (fun i => acting (l i)) := by
  refine ⟨((hb.sub (.const Γ 5)).add (.const Γ 5)).congr (fun _ => by omega),hb,?_⟩
  exact Word.congr a fun i => by
    simp [acting,Acting.restrict_images,Hypergraph.symmetric]

def description {v : ℕ} {l : List (Map v)} (s : Stamp (listGroup l)) :=
  Codec.nat.put s.u ++ (Codec.nat.put s.k ++
    pair ((Codec.permutation s.u).list.put ((acting l).gens.map s.ρ)) (records Tuples.arg s.Z))

structure Shown (Γ : Context α) {b : α → ℕ} {l : ∀ i, List (Map (b i))}
    (s : ∀ i, Stamp (listGroup (l i))) : Prop where
  size : Num Γ (fun i => (s i).u)
  width : Num Γ (fun i => (s i).k)
  images : PermList Γ (fun i => (acting (l i)).gens.map (s i).ρ)
  family : Wire.Records Γ (fun _ => Tuples.arg) (fun i => (s i).Z)

namespace Shown

theorem read (h : Word Γ (fun i => description (s i))) : Shown Γ s := by
  obtain ⟨u,w⟩ := readNat h
  obtain ⟨k,w⟩ := readNat w
  obtain ⟨d,z⟩ := readPair w
  exact ⟨u,k,d,z⟩

theorem write (h : Shown Γ s) : Word Γ (fun i => description (s i)) :=
  h.size.put.append (h.width.put.append (writePair h.images h.family))

theorem lift (h : Shown Γ s) (m : α → ℕ) :
    Shown (Γ.bindFin m) (fun z => s z.1) :=
  ⟨h.size.liftFin m,h.width.liftFin m,h.images.liftFin m,h.family.liftFin m⟩

theorem act (h : Shown Γ s) (hb : Num Γ b) (a : PermList Γ l) (u : ∀ i, listGroup (l i))
    (w : Scan.Table Γ (fun i => (u i).val)) :
    Scan.Table Γ (fun i => ((s i).ρ (u i))⁻¹) :=
  (second_table (D := fun i => acting (l i)) (ρ := fun i => (s i).ρ)
    (present hb a) h.size h.images u w).inv h.size

end Shown

variable {p : ∀ i, List (Map (b i))} {z : ∀ i, listGroup (p i)}
  {B : ∀ i, Base (listGroup (l i)) (X i) (listGroup (p i))}

theorem marker_table (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X)
    (d : Scan.Table Γ (fun i => (z i).val)) :
    Scan.Table Γ (fun i => marker (B i) (z i)) := by
  let m i := (X i).length+1
  apply Scan.table (h.count.add (Num.const Γ 1))
  exact send_num (X := fun w : Pos m => X w.1) (j := fun w => w.2)
    (hb.liftFin m) (a.liftFin m) (h.liftFin m) ((d.inv hb).liftFin m) (Num.finIndex Γ m)

theorem letters_table (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X)
    (w : Shown Γ s) (d : Scan.Table Γ (fun i => (z i).val)) :
    Scan.Table Γ (fun i => letters (s i) (B i) (z i)) := by
  let m i := ((X i).length+1)*(s i).u
  apply Scan.table ((h.count.add (Num.const Γ 1)).mul w.size)
  obtain ⟨e,r⟩ := digits (m := fun y => (X y.1).length+1) (j := Sigma.snd)
    (w.size.liftFin m) (Num.finIndex Γ m)
  let t (y : Pos m) := delta (listGroup (l y.1)) (z y.1).val⁻¹ y.2.divNat
  have u := send_num (X := fun y : Pos m => X y.1) (j := fun y => y.2.divNat)
    (hb.liftFin m) (a.liftFin m) (h.liftFin m) ((d.inv hb).liftFin m) e
  have v := (w.lift m).act (hb.liftFin m) (a.liftFin m) t
    (delta_table (X := fun y : Pos m => X y.1) (j := fun y => y.2.divNat)
      (hb.liftFin m) (a.liftFin m) (h.liftFin m) ((d.inv hb).liftFin m) e)
  exact (v.apply (j := fun y => y.2.modNat) r).add ((w.size.liftFin m).mul u)

end GIE.Descent
