module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Restore
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Distinguishing completed replies from local table jobs

The leading bit comes from the first-section search. On success its
single framed result is already the local answer. In the other case
the displayed lower and upper generators and the marked permutation
supply all three additional fields of the local seed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

private theorem head_flag {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : GI.Vector.Affine.Job M}
    (f : M.G →* Perm m) (z : x.Reply ⊕ x.Seed) :
    (if (Affine.Nonprincipal.dispatch f z).headD false then ones 1 else ones 0) =
      ones (bit (z.isRight = true)) := by
  cases z with
  | inl y => simp only [Sum.isRight_inl,bit_false Bool.false_ne_true]; rfl
  | inr w => rw [Sum.isRight_inr,bit_true rfl]; rfl

private theorem last_frame {α : Type} {Γ : Formula.Context α} {v : α → Bits}
    (h : Word Γ (fun i => Driver.frame (v i))) : Word Γ v := by
  exact (GI.RAM.Quartic.Aligned.Common.Fields.first_word h).congr fun i =>
    (congrArg GI.RAM.Quartic.Aligned.Common.Fields.first
      (List.append_nil (Driver.frame (v i))).symm).trans
      (GI.RAM.Quartic.Aligned.Common.Fields.first_frame (v i) [])

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hw ha hb

set_option maxHeartbeats 450000 in
theorem hasSeed :
    Num Γ (fun i => bit (((u i).first (a i) (b i)).out.isRight = true)) := by
  apply Word.congr ((h.first hw a b ha hb).iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
  intro i
  exact head_flag (M := (u i).frame (a i)) (x := (u i).equation (a i) (b i))
    ((u i).localAction (a i)) ((u i).first (a i) (b i)).out

theorem hit (y : ∀ i, ((u i).equation (a i) (b i)).Reply)
    (hy : ∀ i, ((u i).first (a i) (b i)).out = .inl (y i)) :
    Word Γ (fun i => Solvable.reply ((u i).localAction (a i)) (y i).answer) := by
  apply last_frame
  apply ((h.first hw a b ha hb).drop (Num.const Γ 1)).congr
  intro i
  rw [Source.output,hy]
  rfl

theorem follow (z : ∀ i, ((u i).equation (a i) (b i)).Seed)
    (hz : ∀ i, ((u i).first (a i) (b i)).out = .inr (z i)) :
    Affine.Seed.Input Γ (M := fun i => (u i).frame (a i))
      (fun i => (u i).localAction (a i)) (fun i => (u i).equation (a i) (b i)) z := by
  have t : Word Γ (fun i => Affine.Nonprincipal.seedBytes ((u i).localAction (a i)) (z i)) := by
    apply ((h.first hw a b ha hb).drop (Num.const Γ 1)).congr
    intro i
    rw [Source.output,hz]
    rfl
  unfold Affine.Nonprincipal.seedBytes at t
  obtain ⟨lo,r⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split t
  obtain ⟨hi,g⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split r
  exact ⟨fun i => ⟨(u i).view (a i)⟩,h.degree hw a ha,h.localGenerators hw a ha,lo,hi,last_frame g⟩

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
