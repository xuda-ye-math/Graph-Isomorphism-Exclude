module

public import Isomorphism.SingleExponential.Auxiliary.Components.Number
public import Isomorphism.SingleExponential.Auxiliary.Components.Labels

@[expose] public section

/-!
# From one displayed address to the entire orbit chart

The two center counts bound the scan. A comparison of visited
positions needs only equality of their moved addresses. For a row
lookup, evaluate the recorded label at the corresponding occurrence.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]

variable {z : ∀ i, (q i).Address}

private theorem traverse {α : Type} {Γ : Context α} {m n : α → ℕ}
    {X G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (X i)]
    (ρ : ∀ i, RightAction (G i) (X i)) (x : ∀ i, X i) (f : ∀ i, G i →* Perm (n i))
    (s l : ∀ i, List (G i)) (hn : Num Γ n) (hm : Num Γ m)
    (hs : PermList Γ (fun i => (s i).map (f i))) (h : Seed.Matches Γ ρ x f)
    (e : ∀ i, Sift.stages (ρ i) (x i) (s i) (m i) = l i) (b : ∀ i, (l i).length ≤ m i) :
    PermList Γ (fun i => (l i).map (f i)) := by
  have t := Seed.stages ρ x f s hn hm hs (fun i => by rw [e]; exact b i) h
  exact Word.congr t fun i => congrArg (fun r : List (G i) =>
    (Codec.permutation _).list.put (r.map (f i))) (e i)

namespace Presented

variable (h : Presented Γ q) (u : Marked Γ q z)
include h u

theorem trail : PermList Γ (fun i => ((q i).trail (z i)).map (q i).u) :=
  traverse (fun i => motion (q i).P (q i).R) z (fun i => (q i).u)
    (fun i => (q i).gens) (fun i => (q i).trail (z i))
    h.degree h.toView.total h.labels (h.sameImages u)
    (fun i => (q i).trail_eq (z i)) (fun i => (q i).trail_length (z i))

theorem count : Num Γ (fun i => ((q i).ordered (z i)).count) :=
  (Atom.Probe.count (l := fun i => (q i).trail (z i)) (f := fun i => (q i).u)
    (h.trail u)).congr fun i => ((q i).rows_eq (z i)).symm

theorem position (j : ∀ i, ((q i).ordered (z i)).Index)
    (hj : Num Γ (fun i => (j i).val)) :
    Marked Γ q (fun i => ((q i).ordered (z i)).addr (j i)) := by
  have v := Atom.Probe.get (l := fun i => (q i).trail (z i)) (f := fun i => (q i).u)
    (h.trail u) h.degree (i := fun i => (j i).cast ((q i).rows_eq (z i))) hj
  exact (h.move u (fun i => (q i).carrier (z i) (j i)) v).congr
    fun i => (q i).carrier_eq (z i) (j i)

theorem positions : Positions Γ q (fun i => (q i).ordered (z i)) where
  rows := h.count u
  atRow a := (h.weaken a).position (u.weaken a)

theorem chart : Chart Γ q (fun i => (q i).ordered (z i)) :=
  (h.positions u).chart h

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
