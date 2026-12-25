module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Parent
public import Isomorphism.SingleExponential.Auxiliary.Components.Endpoints

@[expose] public section

/-!
# Realizing the selected cover on an orbit chart

Read the two dimensions from the rectangle and corner bases.
Compute the ambient and parent stabilizer lists in the original
label numbering, then run the threshold selection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Covering

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]
variable {o : ∀ i, (q i).Orbit}

namespace Chart

variable (h : Chart Γ q o) (d : Hand) (a : ∀ i, (o i).Index)
    (ha : Num Γ (fun i => (a i).val))
include h ha

variable (v : Presented Γ q)
include v

theorem extraList :
    PermList Γ (fun i => (extra d (o i) (a i) (q i).gens (q i).top).map (q i).u) := by
  let n := fun i => (List.finRange (o i).count).length
  let t := fun i => (q i).u ∘ Aggregate.step d (o i) (a i) (q i).gens (q i).top
  have len : Num Γ n := h.rows.congr (fun _ => List.length_finRange.symm)
  have hj : Num (Γ.bindFin n) (fun z => ((List.finRange (o z.1).count).get z.2).val) :=
    (Num.finIndex Γ n).congr (fun _ => by rw [List.get_eq_getElem,List.getElem_finRange]; rfl)
  have w := (h.weaken (g := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩).extraLabel d
    (fun z => a z.1) (ha.liftFin n) (v.liftFin n)
    (fun z => (List.finRange (o z.1).count).get z.2) hj
  apply Word.congr (Atom.Probe.mapTables (l := fun i => List.finRange (o i).count) t len w)
  intro i
  dsimp only
  rw [extra,List.map_map]

theorem upperList :
    PermList Γ (fun i => (hierarchy d (o i) (a i) (q i).gens (q i).top).p.map (q i).u) := by
  apply Word.congr (PermList.append (h.generators v a ha) (h.extraList d a ha v))
  intro i
  simp only [hierarchy,List.map_append]

theorem rankShown : Num Γ (fun i => Aggregate.rank (o i) (a i) (q i).V) := by
  apply ((h.point a ha).rectangle v.toView).source.size.congr
  intro i
  exact (finrank_eq_card_basis ((q i).vb ((o i).addr (a i))).2).trans
    (Fintype.card_fin _) |>.symm

theorem costShown : Num Γ (fun i => cost d (o i) (a i)) := by
  have u := h.point a ha
  cases d
  · apply (u.rightCorner v.toView).inclusion.source.size.congr
    intro i
    exact ((finrank_eq_card_basis ((q i).rightFactor ((o i).addr (a i))).2).trans
      (Fintype.card_fin _)).symm
  · apply (u.leftCorner v.toView).inclusion.source.size.congr
    intro i
    exact ((finrank_eq_card_basis ((q i).leftFactor ((o i).addr (a i))).2).trans
      (Fintype.card_fin _)).symm

theorem deck [∀ i, Finite (G i)] (hb : Num Γ (fun i => 2^(Fintype.card (X i)))) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => Aggregate.deck d (o i) (a i) (q i).gens (q i).top
        (q i).u (q i).faithful (q i).V) :=
  CoverRAM.select _ (fun i => (q i).faithful)
    (fun i => hierarchy d (o i) (a i) (q i).gens (q i).top)
    v.degree hb (h.rankShown a ha v) (h.costShown d a ha v)
    (h.rows.congr fun i => ((o i).index (a i)).symm) (h.above d a ha)
    (h.generators v a ha) (h.upperList d a ha v) v.labels

end Chart
end GI.RAM.Auxiliary.SingleExponential.Components
