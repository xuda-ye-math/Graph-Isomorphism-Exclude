module

public import GIReduce.Vector.Affine.Assembly.Support

@[expose] public section

/-!
# Computing the independent local constraints

The square matrix is materialized before the matching pass. Each entry
is a full transporter coset in the common local permutation image.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

namespace Service

variable {a : ℕ} (L : Service a w i)

abbrev Local := Perm (Fin L.chart.n)

def atPair (j k : w.Row) :=
  L.run (w.source i (w.index.symm j)) (w.target i (w.index.symm k))

def matrix : Vector (Vector (Option (GeneratorCoset L.Local)) w.points.length) w.points.length :=
  Vector.ofFn fun j => Vector.ofFn fun k => (L.atPair j k).answer

abbrev grid : Tables.Grid L.Local :=
  let b := L.matrix
  ⟨w.points.length,fun j k => (b.get j).get k⟩

theorem grid_eq (j k : w.Row) : L.grid.cell j k = (L.atPair j k).answer := by
  change (L.matrix[j.val])[k.val] = _
  rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]

theorem grid_exact (j k : w.Row) :
    Tables.entries L.grid.cell j k =
      L.chart.fiber (w.source i (w.index.symm j)) (w.target i (w.index.symm k)) := by
  rw [Tables.entries,L.grid_eq]
  exact (L.atPair j k).exact

theorem rectangle : Rectangle (Tables.entries L.grid.cell) := by
  intro j j' k k' g h r hg hh hr
  rw [L.grid_exact] at hg hh hr ⊢
  obtain ⟨u,hu,rfl⟩ := hg
  obtain ⟨v,hv,rfl⟩ := hh
  obtain ⟨b,hb,rfl⟩ := hr
  exact ⟨u*v⁻¹*b,(w.localAction i).act_ternary hu hv hb,by rw [map_mul,map_mul,map_inv]⟩

theorem local_iff (g : N.G) (j : w.Row) :
    (L.chart.induce g).base j ∈ Tables.entries L.grid.cell j ((L.chart.induce g).outer⁻¹ j) ↔
      g ∈ w.system.table x.target (w.index.symm j) (w.labels.act (w.index.symm j) g) := by
  rw [L.grid_exact]
  change L.chart.map (w.route i (w.index.symm j) g) ∈ L.chart.fiber _
    (w.target i (w.index.symm ((w.rowAction.toPerm g)⁻¹ j))) ↔ _
  rw [w.rowAction.inv_toPerm_apply,w.rowAction_eq,L.chart.fiber_iff,w.test_iff]

theorem all_iff (hs : N.action.Simple) (g : N.G) :
    (∀ j, (L.chart.induce g).base j ∈ Tables.entries L.grid.cell j
      ((L.chart.induce g).outer⁻¹ j)) ↔ g ∈ x.solutions := by
  rw [← w.table_exact hs]
  simp only [L.local_iff]
  exact (w.index.symm.surjective.forall (p := fun j => g ∈ w.system.table x.target j (w.labels.act j g))).symm

def requestsTotal : ℕ := ∑ j : w.Row, ∑ k : w.Row,
  L.requests (w.source i (w.index.symm j)) (w.target i (w.index.symm k))

theorem requests_bound :
    L.requestsTotal ≤ w.points.length ^ 2 * (2 * Natural.letterCap d) := by
  have he (j k : w.Row) := L.bound (w.source i (w.index.symm j)) (w.target i (w.index.symm k))
  simpa [requestsTotal,Row,sq,mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => he j k)

end Service
end GI.Vector.Affine.Job.Seed
