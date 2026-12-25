module

public import GIMachine.Auxiliary.SingleExponential.Components.Choice
public import Isomorphism.SingleExponential.Auxiliary.Components.Check
public import Isomorphism.SingleExponential.Auxiliary.Components.Labels
public import Isomorphism.SingleExponential.Auxiliary.Components.Motion
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Scanning all independent comparisons

For each pair of labels, compare the source to the target over the
identity and the source to its translates over every generator. The
failure selector returns a displayed address in the two splitter orders.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]
variable {z : ∀ i, (q i).Address}

namespace Presented

variable (h : Presented Γ q)
include h

theorem identityTest (u : Marked Γ q z) :
    Num Γ (fun i => bit (1 ∈ solutions (q i).P (q i).R
      (cut (q i).P (q i).R (z i) (q i).x.val)
      (cut (q i).P (q i).R (z i) (q i).y.val))) := by
  have one : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one]
  exact h.passes (fun _ => 1) one _ _
    (u.cut h.toView _ h.source) (u.cut h.toView _ h.target)

theorem sourceTest (u : Marked Γ q z)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Num Γ (fun i => bit (g i ∈ solutions (q i).P (q i).R
      (cut (q i).P (q i).R (z i) (q i).x.val)
      (cut (q i).P (q i).R ((motion (q i).P (q i).R).act (z i) (g i)) (q i).x.val))) :=
  h.passes g hg _ _ (u.cut h.toView _ h.source)
    ((h.move u g hg).cut h.toView _ h.source)

theorem good (u : Marked Γ q z) : Num Γ (fun i => bit ((q i).good (z i))) := by
  let n := fun i => (q i).gens.length
  have hn := Atom.Probe.count (l := fun i => (q i).gens) (f := fun i => (q i).u) h.labels
  have hg := Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u)
    h.labels h.degree
  refine bit_and (h.identityTest u) (allFin hn ?_)
  exact (h.liftFin n).sourceTest (u.liftFin n) (fun j => (q j.1).gens.get j.2) hg

theorem tests : Num (Γ.bindFin fun i => (q i).total)
    (fun z => bit ((q z.1).good ((q z.1).atSlot z.2))) := by
  let n := fun i => (q i).total
  have t := h.liftFin n
  exact t.good (t.toView.atSlot Sigma.snd (Num.finIndex Γ n))

theorem individual : Num Γ (fun i => bit (q i).individual) :=
  (allFin (P := fun i j => (q i).good ((q i).atSlot j)) h.toView.total h.tests).congr
    fun i => congrArg bit (propext (q i).individual_iff.symm)

variable (f : ∀ i, ¬(q i).individual)

theorem index : Num Γ (fun i => ((q i).index (f i)).val) :=
  firstFin (p := fun i => (q i).rejects) h.toView.total (bit_not h.tests)
    (fun i => (q i).index (f i)) (fun i => (q i).rejects_index (f i))
    (fun i => (q i).before (f i))

theorem bad : Marked Γ q (fun i => (q i).bad (f i)) :=
  h.toView.atSlot _ (h.index f)

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
