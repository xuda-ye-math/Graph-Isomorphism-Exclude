module

public import Isomorphism.SingleExponential.Auxiliary.Components.Install
public import Isomorphism.SingleExponential.Auxiliary.Components.Lift
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-!
# Physical inputs of a semisimple comparison

All vector data use the original ambient basis. The coefficient and
vector subspaces are given by their basis inclusions. Matrix lifts are
required just on the supplied ordered list of genuine labels.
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

structure View (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) : Prop where
  algebra : Nonunit.Visible Γ (fun i => (q i).ambient.2)
  space : BasisRAM.Map Γ (fun i => (q i).vBasis.2) (fun i => (q i).ambient.2)
    (fun i => (q i).V.subtype)
  first : BasisRAM.Map Γ (fun i => (q i).aBasis.2) (fun i => (q i).ambient.2)
    (fun i => (q i).P.coeff.val.toLinearMap)
  second : BasisRAM.Map Γ (fun i => (q i).bBasis.2) (fun i => (q i).ambient.2)
    (fun i => (q i).R.coeff.val.toLinearMap)
  source : Word Γ (fun i => vector (q i).ambient.2 (q i).x.val)
  target : Word Γ (fun i => vector (q i).ambient.2 (q i).y.val)
  pLifts : Word Γ (fun i => matrix (q i).ambient.2 ((q i).gens.map fun g =>
    ((q i).P.lift g).val))
  rLifts : Word Γ (fun i => matrix (q i).ambient.2 ((q i).gens.map fun g =>
    ((q i).R.lift g).val))

variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

namespace View

variable (h : View Γ q)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) : View Δ (fun i => q (e i)) :=
  ⟨h.algebra.weaken f,h.space.weaken f,h.first.weaken f,h.second.weaken f,
    h.source.weaken f,h.target.weaken f,h.pLifts.weaken f,h.rLifts.weaken f⟩

theorem reindex (e : β → α) : View (Γ.reindex e) (fun i => q (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem liftFin (n : α → ℕ) : View (Γ.bindFin n) (fun i => q i.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

end View

structure Presented (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    : Prop extends View Γ q where
  degree : Num Γ (fun i => Fintype.card (X i))
  labels : PermList Γ (fun i => (q i).gens.map (q i).u)

namespace Presented

variable (h : Presented Γ q)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) : Presented Δ (fun i => q (e i)) :=
  ⟨h.toView.weaken f,h.degree.weaken f,Word.weaken h.labels f⟩

theorem reindex (e : β → α) : Presented (Γ.reindex e) (fun i => q (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem liftFin (n : α → ℕ) : Presented (Γ.bindFin n) (fun i => q i.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

variable (P : ∀ i, Family (ZMod (p i)) (G i) (W i))
    (hp : Word Γ (fun i => matrix (q i).ambient.2 ((q i).gens.map fun g =>
      ((P i).lift g).val)))
include hp

theorem evaluated (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (q i).ambient.2 ((q i).evaluated (P i) (g i)).val) :=
  Lift.evaluate (fun i => (q i).u) (fun i => (q i).faithful) P (fun i => (q i).gens)
    h.algebra h.degree h.labels hp g hg

theorem evaluations {I : α → Type} (l : ∀ i, List (I i)) (f : ∀ i, I i → G i)
    (hl : PermList Γ (fun i => (l i).map fun t => (q i).u (f i t))) :
    Word Γ (fun i => matrix (q i).ambient.2 ((l i).map fun t =>
      ((q i).evaluated (P i) (f i t)).val)) := by
  let n := fun i => (l i).length
  apply Elimination.map_rows (cs := fun i => (axes (q i).ambient.2).tests) (l := l) _
    (hl.count.congr fun _ => List.length_map _)
  exact (h.liftFin n).evaluated (fun z => P z.1) (hp.liftFin n)
    (fun z => f z.1 ((l z.1).get z.2))
    (Atom.Probe.entries (l := l) (f := fun i t => (q i).u (f i t)) hl h.degree)

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
