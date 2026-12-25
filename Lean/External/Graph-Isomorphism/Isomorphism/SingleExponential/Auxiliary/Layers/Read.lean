module

public import GIMachine.Auxiliary.SingleExponential.Layers.Reading
public import Isomorphism.SingleExponential.Auxiliary.Layers.Report

@[expose] public section

/-!
# Inputs to the residue and higher tests

All algebraic data is read from the context of the site and the
four stored matrices. The proof of coverage at an intermediate
index is not part of this context.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

structure AtRecord {α : Type} {c : ℕ} (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (d : ∀ i, Displayed (w i).x) (t : ∀ i, (w i).Prepared)
    (r : ∀ i, (t i).Ready) : Prop where
  input : Input f Γ w d
  hit : ∀ i, (w i).start (d i) = .done (t i)
  visible : Visible Γ w t
  packet : Word Γ (fun i => (t i).packet (r i))

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}

theorem AtRecord.weaken (h : AtRecord f Γ w d t r) {e : β → α} (g : Inclusion Γ Δ e) :
    AtRecord f Δ (w ∘ e) (fun i => d (e i)) (fun i => t (e i)) (fun i => r (e i)) :=
  ⟨h.input.weaken g,fun i => h.hit (e i),h.visible.weaken g,h.packet.weaken g⟩

theorem AtRecord.reindex (h : AtRecord f Γ w d t r) (e : β → α) :
    AtRecord f (Γ.reindex e) (w ∘ e) (fun i => d (e i)) (fun i => t (e i)) (fun i => r (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem AtRecord.rows (h : AtRecord f Γ w d t r) :
    Stored Γ w t (fun i => (r i).2.val) := Stored.read h.packet

namespace Tests

variable (a : Tests c)

structure Renders : Prop where
  base : ∀ {α : Type} {Γ : Context α} {f : Components.entries.Steps c}
    {w : α → Site} {d : ∀ i, Displayed (w i).x} {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready},
    AtRecord f Γ w d t r → Report f Γ w t r (fun i => a.base (w i) (d i) (t i) (r i))
  higher : ∀ {α : Type} {Γ : Context α} {f : Components.entries.Steps c}
    {w : α → Site} {d : ∀ i, Displayed (w i).x} {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready},
    AtRecord f Γ w d t r → ∀ {j : α → ℕ}, Num Γ j →
    ∀ (h : ∀ i, j i < (t i).initialRank)
    (v : ∀ i, (t i).equation.claim (r i) (j i+1)),
    Report f Γ w t r (fun i => a.higher (w i) (d i) (t i) (r i) (j i) (h i) (v i))

private theorem zero {u : Site} (m : Displayed u.x) (b : u.Prepared) (y : b.Ready)
    {j : ℕ} (e : j = 0) (hj : j < b.initialRank+1) (h : b.equation.claim y j) :
    let v := (a.chain m b y).test j hj h
    Layers.flag (a.base u m b y) = Layers.flag v ∧
      ∀ z, v = .stop z → a.base u m b y = .stop z := by
  exact Layers.initial (b.equation.leftFamily y) (b.equation.rightFamily y)
    (b.equation.targetUnit y) (a.base u m b y) (a.higher u m b y) e hj h

private theorem succ {u : Site} (m : Displayed u.x) (b : u.Prepared) (y : b.Ready)
    {j l : ℕ} (e : j = l+1) (hj : j < b.initialRank+1) (h : b.equation.claim y j)
    (hl : l < b.initialRank) (p : b.equation.claim y (l+1)) :
    let v := (a.chain m b y).test j hj h
    let q := a.higher u m b y l hl p
    Layers.flag q = Layers.flag v ∧ ∀ z, v = .stop z → q = .stop z := by
  subst j
  exact ⟨rfl,fun _ he => he⟩

theorem read (run : a.Renders) (data : AtRecord f Γ w d t r)
    {j : α → ℕ} (num : Num Γ j) (live : ∀ i, j i < (t i).initialRank+1)
    (past : ∀ i, (t i).equation.claim (r i) (j i)) :
    Report f Γ w t r
      (fun i => (a.chain (d i) (t i) (r i)).test (j i) (live i) (past i)) := by
  apply Report.branch _ (bit_isZero num)
  · let e := @Subtype.val α (fun i => j i = 0)
    apply (run.base (data.reindex e)).transfer
    · exact fun i => (a.zero _ _ _ i.property (live i.val) (past i.val)).1
    exact fun i => (a.zero _ _ _ i.property (live i.val) (past i.val)).2
  · let e := @Subtype.val α (fun i => ¬ j i = 0)
    have he (i : {i // ¬ j i = 0}) : j i.val = j i.val - 1 + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr i.property)).symm
    have h i : j (e i) - 1 < (t (e i)).initialRank :=
      Nat.lt_of_succ_lt_succ ((he i).symm ▸ live i.val)
    have p i : (t (e i)).equation.claim (r (e i)) (j (e i) - 1 + 1) := (he i) ▸ past i.val
    apply (run.higher (data.reindex e) ((num.reindex e).sub (Num.const _ 1)) h p).transfer
    · exact fun i => (a.succ _ _ _ (he i) (live i.val) (past i.val) (h i) (p i)).1
    exact fun i => (a.succ _ _ _ (he i) (live i.val) (past i.val) (h i) (p i)).2

end Tests
end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
