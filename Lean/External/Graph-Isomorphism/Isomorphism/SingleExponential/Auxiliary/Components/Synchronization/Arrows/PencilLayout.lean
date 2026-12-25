module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Layout
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.RadicalRead

@[expose] public section

/-!
# Reading the ordered pencil blocks

The selected corner and every one of its child tests are read in
the original ambient corner basis. Only the lengths of the bases
are identified, so every block uses exactly its own canonical rows.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

namespace Pencil

section Setup

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    {i : (vertex q.P q.R d).Center} {N : Subgroup G} {k : ℕ} (T : Fiber A i N k)
    (B : Pencils A (Fintype.card X))

def layout : Layout where
  p := p
  C := Corner i
  n := (q.localBasis d i).1
  b := (q.localBasis d i).2
  k := k
  V := T.block B
  m := width q A B
  r := row q A T B

theorem block_eq (j : Fin k) :
    (T.block B j).restrictScalars (ZMod p) =
      (B.T (T.z j)).map (eqAlg (F := ZMod p) (T.center j)).toLinearMap := by
  let h := T.center j
  ext a
  rw [Submodule.mem_map]
  constructor
  · intro ha
    exact ⟨_, (T.block_mem B j a).mp ha, eqAlg_apply_symm h a⟩
  · rintro ⟨x,hx,rfl⟩
    change eqAlg (F := ZMod p) h.symm (eqAlg (F := ZMod p) h x) ∈ B.T (T.z j)
    rwa [eqAlg_symm_apply]

end Setup

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, (q i).DemandAt d}
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} {T : ∀ i, Fiber (A i) (c i) (N i) (k i)}
    {B : ∀ i, Pencils (A i) (Fintype.card (X i))}

abbrev Here (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) {d : Hand}
    (A : ∀ i, (q i).DemandAt d)
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} (T : ∀ i, Fiber (A i) (c i) (N i) (k i))
    (B : ∀ i, Pencils (A i) (Fintype.card (X i))) :=
  fun i => layout (q i) (A i) (T i) (B i)

private theorem transfer (z : ∀ i, (A i).Index)
    (e : ∀ i, (A i).c (z i) = c i)
    (h : Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (z i))).2)
      (fun i => (B i).T (z i))) :
    Subbasis Γ (fun i => ((q i).localBasis d (c i)).2)
      (fun i => ((B i).T (z i)).map (eqAlg (F := ZMod (p i)) (e i)).toLinearMap) := by
  have he : (fun i => (A i).c (z i)) = c := funext e
  subst c
  convert h using 1
  funext i
  exact Submodule.map_id _

theorem blocks (j : ∀ i, Fin (k i))
    (h : Subbasis Γ (fun i => ((q i).localBasis d ((A i).c ((T i).z (j i)))).2)
      (fun i => (B i).T ((T i).z (j i)))) :
    Subbasis Γ (fun i => ((q i).localBasis d (c i)).2)
      (fun i => ((T i).block (B i) (j i)).restrictScalars (ZMod (p i))) := by
  have e := transfer (q := q) (A := A) (B := B) (fun i => (T i).z (j i))
    (fun i => (T i).center (j i)) h
  convert e using 1
  funext i
  exact block_eq (q i) (A i) (T i) (B i) (j i)

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
