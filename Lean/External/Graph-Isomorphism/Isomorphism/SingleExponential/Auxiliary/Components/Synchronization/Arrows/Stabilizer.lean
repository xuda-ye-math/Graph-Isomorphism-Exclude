module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Operations
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.BridgeDerived
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement

@[expose] public section

/-!
# Physical action on the commutant of the first child

Each column of the stabilizer action is computed in the surrounding
corner and solved back into the displayed commutant. In particular,
the action is available on every computed derived generator.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.FiniteAlgebra.Transport

namespace Arrows

variable {H : Type} [Group H] [DecidableEq H] {s : ℕ}
    (u : H →* Equiv.Perm (Fin s)) (hu : Function.Injective u)
    (l : List H) (hl : listGroup l = ⊤)

def derivedList : List (commutator H) :=
  asMembers _ _ (generated u hu l hl)

theorem derivedList_top : listGroup (derivedList u hu l hl) = ⊤ :=
  asMembers_generated _ _ _

theorem derivedList_map :
    (derivedList u hu l hl).map (u.comp (commutator H).subtype) = (gens u l).map u := by
  rw [derivedList, asMembers, List.map_map]
  exact List.attach_map_val (l := gens u l) (f := u)

end Arrows

namespace Listed

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
include h

theorem homeGenerators :
    PermList Γ (fun i => (homeList (A i) (q i).gens (q i).top).map
      ((q i).u.comp (home (A i)).subtype)) := by
  have z : Num Γ (fun i => (A i).first.val) := Num.const Γ 0
  exact (h.action.movement h.known.degree (fun i => (q i).gens) (fun i => (q i).top) h.known.labels
    (fun i => (A i).trans) (fun i => (A i).first) (fun i => (A i).first) z z).2

theorem homeOperators :
    Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (A i).first)).2)
      (fun i => (operators ((A i).rules.K (A i).first)).toSubmodule) := by
  have l := h.atRow (fun i => (A i).first) (Num.const Γ 0)
  have a := h.known.toView.localCorner d (fun i => (A i).c (A i).first) l.center
  have t := Arrows.centralizer (V := fun i => ((A i).rules.K (A i).first).toSubmodule)
    a.algebra l.kernel
  exact t

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
