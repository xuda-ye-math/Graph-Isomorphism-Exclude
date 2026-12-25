module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Send
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Answer
public import Isomorphism.SingleExponential.Auxiliary.Operators.Assembly
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Table

@[expose] public section

/-!
# Reading and merging the archived branches of a parent pair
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

open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

variable (k : BranchProgram)
variable {M : α → ℕ} {c : ℕ} (hc : 32 ≤ c)
    (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (X i)) (M i - 1))
    (hs : ∀ i, 1 ≤ Fintype.card (X i))
variable (r : ∀ i, Raw (q i) (A i) (B i))
    (log : Direct.Returned Γ (fun i => schedule (q i) (A i) (B i) k hc (b i) (hs i)) r)

include D hb log

/-- Fetch the requested branch and apply its offset to the representative alone. -/
theorem branchWord (j t : ∀ i, (B i).F.deck.Index) (z : ∀ i, Slot (Fintype.card (X i)))
    (hj : Num Γ (fun i => (j i).val)) (ht : Num Γ (fun i => (t i).val))
    (hz : Num Γ (fun i => (z i).val)) :
    Word Γ (fun i => Solvable.reply (q i).u (Routes.shifted (B i).F.deck (j i) (t i)
      (replies (q i) (A i) (B i) (r i) (j i) (t i)) (z i))) := by
  let slot := fun i => address (Fintype.card (X i)) (B i).F.deck.size (z i,j i,t i)
  have hslot : Num Γ (fun i => (slot i).val) :=
    (ht.add (D.size.mul hj)).add ((D.size.mul D.size).mul hz)
  have raw := log.get (e := id) ⟨id,fun _ _ => rfl⟩ slot hslot
  have out : Word Γ (fun i => Solvable.reply
      ((q i).u.comp (N (B i).F.deck (j i)).subtype)
      (replies (q i) (A i) (B i) (r i) (j i) (t i) (z i))) := by
    apply raw.congr
    intro i
    let W := fun x (v : Packet (q i) (A i) (B i) x) =>
      Solvable.reply ((q i).u.comp (N (B i).F.deck x.2.1).subtype) v.answer
    exact (output (q i) (A i) (B i) (r i) W (j i) (t i) (z i)).symm
  exact Solvable.shift (fun i => (q i).u) (fun i => (N (B i).F.deck (j i)).subtype)
    (fun i => offset (B i).F.deck (j i) (t i) (z i))
    (fun i => replies (q i) (A i) (B i) (r i) (j i) (t i) (z i))
    D.degree (RouteRAM.offsetWord D j hj hb z hz t ht) out

theorem streamWord (j t : ∀ i, (B i).F.deck.Index) (hj : Num Γ (fun i => (j i).val))
    (ht : Num Γ (fun i => (t i).val)) :
    Word (Γ.bindFin (fun i => 2 ^ (2 * Fintype.card (X i))))
      (fun z => Solvable.reply (q z.1).u (Routes.shifted (B z.1).F.deck (j z.1) (t z.1)
        (replies (q z.1) (A z.1) (B z.1) (r z.1) (j z.1) (t z.1)) z.2)) := by
  exact branchWord (Γ := Γ.bindFin (fun i => 2 ^ (2 * Fintype.card (X i))))
    (fun v => q v.1) (fun v => A v.1) (fun v => B v.1)
    (D.liftFin _) (hb.liftFin _) k hc (fun v => b v.1) (fun v => hs v.1)
    (fun v => r v.1) (log.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩)
    (fun v => j v.1) (fun v => t v.1) Sigma.snd
    (hj.liftFin _) (ht.liftFin _) (Num.finIndex Γ _)

theorem cellWord (j t : ∀ i, (B i).F.deck.Index) (hj : Num Γ (fun i => (j i).val))
    (ht : Num Γ (fun i => (t i).val)) :
    Word Γ (fun i => Solvable.reply (q i).u
      (cell (q i) (A i) (B i) (r i) (j i) (t i))) := by
  have hr := streamWord q A B D hb k hc b hs r log j t hj ht
  dsimp only [cell, Routes.merge]
  exact AnchorRAM.Moving.merge (fun i => (q i).u) (fun i => (q i).faithful)
    (fun _ => groupMember) (fun _ => groupMember_spec)
    (fun i => Routes.shifted (B i).F.deck (j i) (t i)
      (replies (q i) (A i) (B i) (r i) (j i) (t i))) D.degree (slots hb) hr

variable (labels : PermList Γ (fun i => (q i).gens.map (q i).u))
include labels

theorem visible : SmallTable.Visible Γ
    (fun i => problem (q i) (A i) (B i) (r i)) := by
  refine ⟨D.degree,hb,D.size,labels,D.actionList (fun i => (q i).gens) labels,?_⟩
  intro β Δ e f j t hj ht
  exact cellWord (fun i => q (e i)) (fun i => A (e i)) (fun i => B (e i)) (D.weaken f)
    (hb.weaken f) k hc (fun i => b (e i)) (fun i => hs (e i))
    (fun i => r (e i)) (log.weaken f) j t hj ht

theorem finishWord :
    Word Γ (fun i => Solvable.reply (q i).u (finish (q i) (A i) (B i) (r i)).answer) :=
  SmallTable.solver.physical (visible q A B D hb k hc b hs r log labels)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Branches
