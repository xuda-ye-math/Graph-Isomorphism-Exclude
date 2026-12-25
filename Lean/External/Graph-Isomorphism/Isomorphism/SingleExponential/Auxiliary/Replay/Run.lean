module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Handles

@[expose] public section

/-!
# Compiling the complete auxiliary recursion

One normalization operation and one normalized restriction instruction
suffice. The resulting formula has no recursive service parameter. The
initial allowance uses the displayed degree and charged dimension. The
mass and the forest bank occur only in the proof of sufficiency.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c k : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D} {env : P → ℕ}
    {α : Type} {Γ : Context α}
    (compact : Compact E env k) (inspect : Inspector E) (restrict : Restrictor E)

include compact inspect restrict

theorem run {x : α → Node B read} (v : Visible E Γ x)
    (hm : Num Γ (fun i => (read (x i).p).M)) (he : Num Γ (fun i => env (x i).p)) :
    Word Γ (fun i => Solvable.reply (action (read (x i).p)) (D.solve (x i)).value.answer) := by
  have hn : Num Γ (fun i => Contract.fuel c C (read (x i).p).degree (read (x i).p).M) :=
    ((Num.const _ 8).mul (Cap.fixed_power v.budget (Size.rate c C + 512 + C))).mul
      (Cap.fixed_power hm (Size.power c))
  have hb : Num Γ (fun i => capacity c (read (x i).p) (env (x i).p)) :=
    ((v.degree.add ((Cap.fixed_power v.budget (4*c)).mul hm)).add he).add (Num.const _ 2)
  have hw : Num Γ (fun i => width k (capacity c (read (x i).p) (env (x i).p))) :=
    ((hb.add ((Num.const _ 6).mul (Cap.fixed_power hb k))).add
      (Cap.fixed_power hb 7)).add (Num.const _ 5)
  exact Affine.Mixed.Replay.Machine.Handles.run (M := E.machine)
    (r := fun i => .compare (x i)) (handles inspect restrict v.budget) v.compare hn
    (fun i => D.enough (x i)) hw (fun i => compact.fits (x i))

theorem root (p : α → P) (l : ∀ i, List (read (p i)).G) (top : ∀ i, listGroup (l i) = ⊤)
    (hs : Num Γ (fun i => (read (p i)).degree))
    (hb : Num Γ (fun i => 2 ^ (read (p i)).degree))
    (hd : Word Γ (fun i => E.data (p i)))
    (ht : Word Γ (fun i => E.forest (p i) (B.start (read (p i)))))
    (hl : PermList Γ (fun i => (l i).map (action (read (p i)))))
    (hm : Num Γ (fun i => (read (p i)).M)) (he : Num Γ (fun i => env (p i))) :
    Word Γ (fun i => Solvable.reply (action (read (p i)))
      (D.answer (p i) (l i) (top i))) :=
  run compact inspect restrict (initial p l top hs hb hd ht hl) hm he

theorem root_budget (p : α → P) (l : ∀ i, List (read (p i)).G)
    (top : ∀ i, listGroup (l i) = ⊤) (hs : Num Γ (fun i => (read (p i)).degree))
    (budget : ∃ n, Num Γ n ∧ ∀ i, 2 ^ (read (p i)).degree ≤ n i)
    (hd : Word Γ (fun i => E.data (p i)))
    (ht : Word Γ (fun i => E.forest (p i) (B.start (read (p i)))))
    (hl : PermList Γ (fun i => (l i).map (action (read (p i)))))
    (hm : Num Γ (fun i => (read (p i)).M)) (he : Num Γ (fun i => env (p i))) :
    Word Γ (fun i => Solvable.reply (action (read (p i)))
      (D.answer (p i) (l i) (top i))) := by
  obtain ⟨_,hn,le⟩ := budget
  exact root compact inspect restrict p l top hs
    ((Cap.capped hn hs).congr fun i => min_eq_right (le i)) hd ht hl hm he

end GI.RAM.Auxiliary.SingleExponential.Adaptive
