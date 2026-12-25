module

public import Isomorphism.LogSquared.LightRAM.Origin
public import Isomorphism.LogSquared.LightRAM.Start
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Size

@[expose] public section

/-! # Uniform storage bounds throughout the actual tree -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed

variable {mail : Job → Bits} {j k : Job}

theorem lengths (v : (machine mail).Visit j k) :
    k.N.R.ambient.length ≤ j.N.R.ambient.length + k.B.b * k.B.b ∧
    k.N.R.actual.length ≤ j.N.R.actual.length + k.B.b * k.B.b := by
  cases v with
  | root => exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | @child a _ _ step =>
    simp only [machine] at step
    obtain ⟨i,q,h,b,rfl,_⟩ := a.edge (k := k) step
    have p : Nat.card a.B.P = a.B.b := (Nat.card_congr a.B.v).trans (Nat.card_fin _)
    have l := a.N.R.child_lengths a.z.p i
    rw [p] at l
    exact ⟨l.1.trans (Nat.le_add_left _ _),l.2.trans (Nat.le_add_left _ _)⟩


theorem dimension (v : (machine mail).Visit j k) : k.dim = j.dim := by
  induction v with
  | root => rfl
  | @child a b _ step ih =>
    simp only [machine] at step
    obtain ⟨i,q,h,c,rfl,_⟩ := a.edge (k := b) step
    exact ih

theorem width (h : j.tracked) (v : (machine mail).Visit j k) : k.width ≤ j.width := by
  obtain ⟨_,e,hd,_⟩ := inherited h v
  exact Nat.add_le_add hd (congrArg Local.Setup.b e).le

theorem fits {n : ℕ} (h : j.tracked)
    (bound : ∀ x, (machine mail).Visit j x → (mail x).length ≤ n) :
    (machine mail).Fits j (n + Local.replyWidth j.width) := by
  intro x v
  have z := Local.short_size x.act (EqualizerRAM.actual_faithful x.N.R x.B.v)
    x.plan.answer x.plan.short (width h v)
  exact ⟨(bound x v).trans (Nat.le_add_right _ _),z.trans (Nat.le_add_left _ _)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
