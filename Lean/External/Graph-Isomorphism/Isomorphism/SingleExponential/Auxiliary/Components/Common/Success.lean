module

public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Spaces

@[expose] public section

/-!
# Observing success and extracting the common lifts

The identity test uses the target transfer. Source tests are performed
in the top generator order and keep repetitions. Successful corrections
are multiplied by the same calibrated lifts as in the local motions.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

variable [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

namespace Listed

variable (h : Listed Γ q d A)
include h

theorem targetCode : Word Γ (fun i => unitCode ((q i).sideBasis d).2
    (Common.seek (A i).rules ((q i).sideBasis d).2 (A i).rules.V)) :=
  CommonRAM.run h.sideRing h.joint h.transfer

theorem sourceCode (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => unitCode ((q i).sideBasis d).2
      (Common.seek (A i).rules ((q i).sideBasis d).2 (Common.anchors (A i).rules (g i)))) :=
  CommonRAM.run h.sideRing h.joint (h.anchors g hg)

theorem successful : Num Γ (fun i => bit (Common.Successful (A i).rules (q i).gens)) := by
  let n := fun i => (q i).gens.length
  have hn := Atom.Probe.count (l := fun i => (q i).gens) (f := fun i => (q i).u) h.known.labels
  have hg := Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u)
    h.known.labels h.known.degree
  have x := present ((h.liftFin n).sourceCode (fun z => (q z.1).gens.get z.2) hg)
  refine bit_and ((present h.targetCode).congr ?_) (allFin hn (x.congr ?_))
  · intro i
    exact congrArg bit (propext (Common.target_test _ _))
  · intro z
    exact congrArg bit (propext (Common.source_test _ _ _))

theorem lift (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i)))
    (u : ∀ i, ((q i).side d).coeffˣ)
    (hu : Word Γ (fun i => vector ((q i).sideBasis d).2 (u i).val)) :
    Word Γ (fun i => vector (q i).ambient.2 (Common.lift ((q i).side d) (g i) (u i)).val) :=
  h.known.algebra.mul (fun i => (u i).val.val) (fun i => (((q i).side d).lift (g i)).val)
    ((h.known.toView.side d).apply _ hu) (h.known.atLabel d g hg)

variable (s : ∀ i, Common.Successful (A i).rules (q i).gens)

theorem shift : Word Γ (fun i => vector (q i).ambient.2
    ((s i).finish ((q i).sideBasis d).2 (q i).top).shift.val) := by
  have hg : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.known.degree) fun i => by simp only [map_one]
  apply h.lift (fun _ => 1) hg
  exact value h.targetCode _ (fun i => (Option.some_get _).symm)

theorem lifts : Word Γ (fun i => matrix (q i).ambient.2 ((q i).gens.map fun g =>
    (((s i).finish ((q i).sideBasis d).2 (q i).top).lift g).val)) := by
  let n := fun i => (q i).gens.length
  have hn := Atom.Probe.count (l := fun i => (q i).gens) (f := fun i => (q i).u) h.known.labels
  have hg := Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u)
    h.known.labels h.known.degree
  let g := fun z : Σ i, Fin (n i) => (q z.1).gens.get z.2
  have c := (h.liftFin n).sourceCode g hg
  apply list_map hn
  apply (h.liftFin n).lift g hg
  exact value c _ (fun _ => (Option.some_get _).symm)

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
