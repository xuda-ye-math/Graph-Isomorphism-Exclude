module

public import Isomorphism.LogSquared.FrameRAM.CascadeFold
public import Isomorphism.LogSquared.FrameRAM.CascadeDualMany
public import Isomorphism.LogSquared.FrameRAM.PassPath

@[expose] public section

/-! # Bounded adaptive iteration with only the executed queries in the bill -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open Blocks.Sections
variable {N B : α → ℕ} {f : α → Policy} {c : α → Control} {w : α → ℕ}
    {S : α → ℕ → Type} {m : ∀ i, Fin (N i) → ℕ}
    (put : ∀ i j, S i j → Bits) (start : ∀ i, S i 0)

theorem Paid.loop (hn : Num Γ N) (hi : Word Γ (fun i => put i 0 (start i)))
    (hb : Num Γ B) (small : ∀ i j (q : S i j), (put i j q).length ≤ B i)
    (step : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (j : ∀ i, Fin (N (e i))) (q : ∀ i, S (e i) (j i).val),
        Num Δ (fun i => (j i).val) → Word Δ (fun i => put (e i) (j i).val (q i)) →
        Paid Δ (c ∘ e) (w ∘ e) (f ∘ e) (fun i => m (e i) (j i))
          (fun i => put (e i) ((j i).val+1))) :
    Paid Γ c w f (fun i => ((List.finRange (N i)).map (m i)).sum) (fun i => put i (N i)) := by
  let J := fun i => Σ j : Fin (N i), S i j.val
  obtain ⟨s,v,law,ok⟩ := Cascade.select (Γ := Γ) (f := f) (J := J)
    (Y := fun i q => S i (q.1.val+1)) (fun _ q => ones q.1.val)
    (fun i q => put i q.1.val q.2) (fun i q => put i (q.1.val+1))
    (fun i q _ l => StrictBill (c i) (w i) (m i q.1) l)
    (fun inc q hj hw => step inc (fun i => (q i).1) (fun i => (q i).2) hj hw)
  let go := fun i (j : Fin (N i)) (q : S i j.val) => v i ⟨j,q⟩
  let path := BoundedPass.path start go
  let pos := fun i (j : Fin (N i)) => (⟨j,path i j.val j.isLt.le⟩ : J i)
  let calls := fun i j => s i (pos i j)
  let state := BoundedPass.tape put start go
  have h : Fold.Turn Γ N (fun i j => dialogue (f i) (calls i j)) state := by
    intro β Δ e inc j hj hw
    have a := law inc (fun i => pos (e i) (j i)) hj
      (hw.congr fun i => BoundedPass.read put start go (e i) _ (j i).isLt.le)
    exact a.congr (fun _ => rfl) (fun i => (BoundedPass.advance put start go (e i) (j i)).symm)
  have b : Stage Γ (fun i => dialogue (f i) ((List.finRange (N i)).flatMap (calls i)))
      (fun i => state i (N i)) := fold (w := state) (f := f) (s := calls)
    (hi.congr fun i => (BoundedPass.read put start go i 0 (Nat.zero_le _)).symm) hn h hb
    (fun i j hj => (congrArg List.length (BoundedPass.read put start go i j hj)).le.trans
      (small _ _ _))
  exact ⟨fun i => (List.finRange (N i)).flatMap (calls i),fun i => path i (N i) le_rfl,
    weaken b (fun _ => rfl) (fun i => BoundedPass.read put start go i _ le_rfl),
    fun i => StrictBill.collect _ (fun j => ok i (pos i j))⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
