module

public import GIE.Orbits.Read

@[expose] public section

/-! # The generator test for strict refinement -/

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

variable {q : Gap}

def invariant (s : Stamp q.R) (z : q.R) :=
  ∀ j : Fin s.Z.length, rename (s.ρ z)⁻¹ (s.Z.get j) ∈ s.Z

theorem invariant_iff (s : Stamp q.R) (z : q.R) :
    invariant (q := q) s z ↔ z.val ∈ s.fixes := by
  rw [s.mem]
  constructor
  · intro d
    apply Finset.eq_of_subset_of_card_le _ (by rw [Stamp.shift,Finset.card_map])
    intro t ht
    obtain ⟨x,m,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    exact List.mem_toFinset.mpr (d j)
  · intro h j
    apply List.mem_toFinset.mp
    rw [← h]
    exact Finset.mem_map.mpr ⟨_,List.mem_toFinset.mpr (s.Z.get_mem j),rfl⟩

theorem test_iff (r : Probe q) :
    (∀ j, invariant (q := q) r.stamp (q.cover.generators.get j)) ↔ ¬ r.success := by
  constructor
  · intro h
    have c : q.R ≤ r.stamp.fixes := by
      change listGroup q.group ≤ _
      rw [← cover_gens,listGroup,Subgroup.closure_le]
      intro y m
      obtain ⟨g,v,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp v
      exact (invariant_iff _ _).mp (h j)
    rintro ⟨x,hx⟩
    exact hx ((r.stamp.mem x).mp (c x.property))
  · intro h j
    apply (invariant_iff (q := q) _ _).mpr
    apply (r.stamp.mem _).mpr
    exact Classical.byContradiction fun x => h ⟨_,x⟩

theorem member_bit {x : ∀ i, Tuple (k i) (u i)} {l : ∀ i, List (Tuple (k i) (u i))}
    (hu : Num Γ u) (hk : Num Γ k) (a : Word Γ (fun i => Tuples.arg (x i)))
    (b : Wire.Records Γ (fun _ => Tuples.arg) l) : Truth Γ (fun i => x i ∈ l i) := by
  let m i := (l i).length
  apply Truth.iff (Truth.any (F := fun i j => (l i).get j = x i) b.count
    (tuple_eq (x := fun z : Pos m => (l z.1).get z.2) (y := fun z => x z.1)
      (hu.liftFin m) (hk.liftFin m) b.entries (a.liftFin m)))
  exact fun _ => List.mem_iff_get.symm

theorem contained_bit {g : ∀ i, Perm (Fin (u i))}
    {l : ∀ i, List (Tuple (k i) (u i))} (hu : Num Γ u) (hk : Num Γ k)
    (b : Wire.Records Γ (fun _ => Tuples.arg) l) (hg : Scan.Table Γ g) :
    Truth Γ (fun i => ∀ j, rename (g i) ((l i).get j) ∈ l i) := by
  let m i := (l i).length
  let t (y : Pos m) := (l y.1).get y.2
  have d := Tuples.renamed (x := t) (hg.liftFin m) b.entries
  have c := member_bit (x := fun y => rename (g y.1) (t y)) (l := fun y => l y.1)
    (hu.liftFin m) (hk.liftFin m) d (b.liftFin m)
  exact Truth.all (F := fun i j => rename (g i) ((l i).get j) ∈ l i) b.count c

theorem invariant_bit {s : ∀ i, Stamp (e i).R} (w : Given Γ e)
    (h : Shown (l := fun i => (e i).group) Γ s) (z : ∀ i, (e i).R)
    (a : Scan.Table Γ (fun i => (z i).val)) :
    Truth Γ (fun i => invariant (q := e i) (s i) (z i)) := by
  exact contained_bit (l := fun i => (s i).Z) (g := fun i => ((s i).ρ (z i))⁻¹)
    h.size h.width h.family (h.act w.degree w.group z a)

theorem Probe.Visible.test {r : ∀ i, Probe (e i)} (h : Probe.Visible Γ r) (w : Given Γ e) :
    Truth Γ (fun i => (r i).success) := by
  let m i := (e i).cover.generators.length
  have v := mapped_entry (fun i => (e i).cover.generators)
    (fun i => (e i).R.subtype) w.cover.gens w.degree
  have g := invariant_bit (s := fun z : Pos m => (r z.1).stamp) (w.lift m)
    ((h.shown w).lift m) (fun z => (e z.1).cover.generators.get z.2) v
  have c : Num Γ m := w.cover.gens.count.congr (fun _ => List.length_map _)
  exact (Truth.all (F := fun i j => invariant (q := e i) (r i).stamp
    ((e i).cover.generators.get j)) c g).neg.iff (fun i => (not_congr (test_iff _)).trans not_not)

end GIE.Descent.Gap
