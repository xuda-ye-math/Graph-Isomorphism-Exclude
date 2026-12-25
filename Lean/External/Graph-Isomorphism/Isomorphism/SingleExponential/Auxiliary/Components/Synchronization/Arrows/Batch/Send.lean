module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Board
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Handle
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Routes

@[expose] public section

/-!
# Sending the parent-pair requests in branch-major order
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.Normalization

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    {d : Hand} (A : ∀ i, (q i).DemandAt d)
    (B : ∀ i, Tree.ThinFailure (A i) (q i).gens (Fintype.card (X i)) largeLevelC)
    (D : CoverRAM.Display Γ (fun i => (q i).u) (fun i => (B i).F.deck))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))

theorem slots {s : α → ℕ} (u : Num Γ (fun i => 2 ^ s i)) :
    Num Γ (fun i => 2 ^ (2 * s i)) :=
  (u.mul u).congr fun i => by rw [two_mul, pow_add]

theorem positionNum {s n : α → ℕ} (hn : Num Γ n)
    (t : ∀ i, Fin (2 ^ (2 * s i) * (n i * n i))) (ht : Num Γ (fun i => (t i).val)) :
    Num Γ (fun i => ((address (s i) (n i)).symm (t i)).1.val) ∧
    Num Γ (fun i => ((address (s i) (n i)).symm (t i)).2.1.val) ∧
    Num Γ (fun i => ((address (s i) (n i)).symm (t i)).2.2.val) := by
  have outer := Atom.Prime.divide ht (hn.mul hn)
  have cell : Num Γ (fun i => (t i).modNat.val) :=
    (ht.sub ((hn.mul hn).mul outer)).congr fun _ => Nat.mod_eq_sub_mul_div.symm
  have row := Atom.Prime.divide cell hn
  exact ⟨outer, row, (cell.sub (hn.mul row)).congr fun _ => Nat.mod_eq_sub_mul_div.symm⟩

variable (V : Visible Γ q d (fun i => (B i).F.child) (fun i => (B i).v))
    (P : Synchronization.Tree.ProjMap Γ (fun i => (B i).F.proj))
    (k : BranchProgram) (hk : k.Renders)

include D hb V P hk

theorem render (j t : ∀ i, (B i).F.deck.Index) (z : ∀ i, Slot (Fintype.card (X i)))
    (hj : Num Γ (fun i => (j i).val)) (ht : Num Γ (fun i => (t i).val))
    (hz : Num Γ (fun i => (z i).val)) :
    Double.Read Γ (fun i => (request (q i) (A i) (B i) k (j i) (t i) (z i)).job) :=
  hk q A B j t (fun i => N (B i).F.deck (j i)) (fun i => labels (q i) (A i) (B i) (j i))
    (fun i => offset (B i).F.deck (j i) (t i) (z i)) (fun i => le (B i).F.deck (j i))
    (fun i => fixes (q i) (A i) (B i) (j i))
    (fun i => gens_top (B i).F.deck (q i).u (q i).faithful (j i))
    (fun i => moves (B i).F.deck (j i) (t i) (z i))
    V D P D.degree hb hj ht (RouteRAM.gensWord D j hj)
    (RouteRAM.offsetWord D j hj hb z hz t ht)

variable {M : α → ℕ} {c : ℕ} (hc : 32 ≤ c)
    (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (X i)) (M i - 1))
    (hs : ∀ i, 1 ≤ Fintype.card (X i))

theorem inputs : Direct.Inputs Γ
    (fun i => schedule (q i) (A i) (B i) k hc (b i) (hs i)) := by
  refine ⟨(slots hb).mul (D.size.mul D.size),?_⟩
  intro β Δ e f t ht
  let x := fun i => position (q (e i)) (A (e i)) (B (e i)) (t i)
  obtain ⟨hz,hj,ht'⟩ := positionNum (s := fun i => Fintype.card (X (e i)))
    (D.size.weaken f) t ht
  exact render (fun i => q (e i)) (fun i => A (e i)) (fun i => B (e i)) (D.weaken f)
    (hb.weaken f) (V.weaken f) (P.weaken f) k hk
    (fun i => (x i).2.1) (fun i => (x i).2.2) (fun i => (x i).1) hj ht' hz

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches
