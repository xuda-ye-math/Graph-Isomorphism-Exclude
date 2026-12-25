module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Tests

@[expose] public section

/-!
# Full stabilizer saturation of the test space

The inverse transversal entries are read in the original faithful action.
The same ordered list is used to concatenate the operator images in the
commutant before embedding their span into the corner.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate

section Sum

variable {α : Type} {Γ : Context α} {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {H E C : α → Type} [∀ i, Group (H i)] [∀ i, Ring (E i)]
    [∀ i, Algebra (ZMod (p i)) (E i)] {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (E i)}
    [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (C i)}
    {u : ∀ i, E i →ₗ[ZMod (p i)] C i} {V : ∀ i, Submodule (ZMod (p i)) (E i)}

theorem Arrows.totalDisplay (e : BasisRAM.Map Γ b c u) (v : Subbasis Γ b V)
    (a : ∀ i, H i →* E i ≃ₐ[ZMod (p i)] E i) (l : ∀ i, List (H i))
    (hl : Num Γ (fun i => (l i).length))
    (m : BasisRAM.Map (Γ.bindFin fun i => (l i).length)
      (fun z => b z.1) (fun z => b z.1)
      (fun z => (a z.1 ((l z.1).get z.2)⁻¹).toLinearMap))
    (cover : ∀ i g, ∃ r ∈ l i, g * r⁻¹ ∈ commutator (H i))
    (inv : ∀ i, ∀ g ∈ commutator (H i), ∀ t ∈ V i, a i g t ∈ V i) :
    Subbasis Γ c (fun i => (total (a i) (V i)).map (u i)) := by
  let xs := fun i => Common.rows (b i) (V i)
  have hx := Arrows.translatesWord a l hl xs (CommonRAM.rows v) m
  have hy := e.pushRows (fun i => translateRows (a i) (xs i) (l i)) hx
  refine reduced e.target _ _ (fun i => ?_) hy
  rw [row_span_map, total_rows _ _ _ _ (Common.rows_span (b i) (V i)) (cover i) (inv i)]

end Sum

namespace Listed

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
include h hb

theorem saturated (x : ∀ i, operators ((A i).rules.K (A i).first))
    (hx : Subbasis Γ (fun i => (q i).testBasis d (A i))
      (fun i => tests (A i).rules (A i).first (x i))) :
    Subbasis Γ (fun i => (q i).homeBasis d (A i))
      (fun i => embedded (A i).rules (A i).first (x i)) := by
  classical
  have : ∀ i, Finite (G i) := fun i => Finite.of_injective (q i).π (q i).inj
  let u := fun i => (q i).u.comp (home (A i)).subtype
  let hu : ∀ i, Function.Injective (u i) :=
    fun i => (q i).faithful.comp (home (A i)).subtype_injective
  let l := fun i => homeList (A i) (q i).gens (q i).top
  have hl : ∀ i, listGroup (l i) = ⊤ := fun i => homeTop (A i) (q i).gens (q i).top
  let r := fun i => reps (Fintype.card (X i)) (l i)
  have w := Derived.repsWord u hu l hl h.known.degree hb h.homeGenerators
  let k := fun i => (r i).length
  have n := Atom.Probe.count (l := r) (f := fun i => u i) w
  have g := Atom.Probe.entries (l := r) (f := fun i => u i) w h.known.degree
  have t := (h.liftFin k).homeAction (fun z => ((r z.1).get z.2)⁻¹)
    (Word.congr (g.inv (h.known.degree.liftFin k)) fun z => by
      change _ = (Codec.permutation _).put ((u z.1) ((r z.1).get z.2)⁻¹)
      rw [map_inv])
  have he := Arrows.totalDisplay (b := fun i => (q i).testBasis d (A i))
    (V := fun i => tests (A i).rules (A i).first (x i)) h.homeOperators hx
    (fun i => stabilizerAction (A i).rules (A i).first) r n t
    (fun i => covers (u i) (hu i) (l i) (hl i))
    (fun i => tests_closed (A i).rules (A i).first (x i))
  exact he

theorem baseSpace (lin : ∀ i, (A i).Linear)
    (zero : ∀ i, Ring.jacobson ((A i).rules.K (A i).first) = ⊥)
    [∀ i, Finite (G i)] :
    Subbasis Γ (fun i => (q i).homeBasis d (A i))
      (fun i => (localSeed (A i) (lin i) ((q i).homeBasis d (A i)) (q i).D
        (q i).π (q i).inj (q i).u (q i).faithful (q i).gens (q i).top (zero i)).T) := by
  have : ∀ i, IsSemisimpleRing ((A i).rules.K (A i).first) :=
    fun i => Synchronization.SmallRoot.semisimple_of_jacobson (A i) (zero i) (A i).first
  exact h.saturated hb (fun i => (q i).chosen d (A i) (lin i)) (h.testsAtFirst hb lin)

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
