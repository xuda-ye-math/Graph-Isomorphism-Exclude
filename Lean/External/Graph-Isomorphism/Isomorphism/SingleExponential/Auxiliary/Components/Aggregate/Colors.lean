module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Kernel
public import GIMachine.Auxiliary.SingleExponential.Components.Aggregate.Colors
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Visible

@[expose] public section

/-!
# The displayed aggregate color comparison

Use the two annihilator ranks at each queried index. The full bit
and the compressed non-full answer require no extra packet fields.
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
variable [∀ i, DecidableEq (G i)]

namespace Chart

variable (h : Chart Γ q o) (v : Presented Γ q)
    {D : ∀ i, Deck (G i)}
    (u : CoverRAM.Display Γ (fun i => (q i).u) D)
    (a : ∀ i, (o i).Index) (ha : Num Γ (fun i => (a i).val))
    (d : Hand)
include h v u ha

theorem colors :
    ColorRAM.Read Γ (fun i => (q i).u) D
      (fun i => ranks d (o i) (a i) (D i) (q i).x.val)
      (fun i => ranks d (o i) (a i) (D i) (q i).y.val) := by
  refine ⟨u,?_⟩
  intro β Δ e t j hj
  have s := v.weaken t
  exact ⟨(h.weaken t).color s (u.weaken t) (fun i => a (e i)) (ha.weaken t) j hj d _ s.source,
    (h.weaken t).color s (u.weaken t) (fun i => a (e i)) (ha.weaken t) j hj d _ s.target⟩

variable (c : ∀ i, Cluster (q i).V (q i).x.val (q i).y.val d (o i) (a i) (D i))

theorem colorFull :
    Num Γ (fun i => bit ((c i).pattern.colors = Set.univ)) :=
  (h.colors v u a ha d).full.congr fun i =>
    congrArg (fun S => bit (S = Set.univ)) (c i).colors_eq

theorem colorCut (S : SmallTable.Solver) (e : ∀ i, (c i).pattern.colors ≠ Set.univ)
    (hb : Num Γ (fun i => 2^(Fintype.card (X i)))) :
    Word Γ (fun i => Solvable.reply (q i).u
      ((c i).cut (q i).u (q i).faithful (q i).gens (q i).top S (e i)).answer) :=
  (h.colors v u a ha d).restriction (fun i => (q i).gens) (fun i => (q i).top)
    v.labels hb S (fun i => (c i).nonfull (e i))

end Chart

end GI.RAM.Auxiliary.SingleExponential.Components
