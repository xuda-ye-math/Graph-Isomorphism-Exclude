module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Size

@[expose] public section

/-!
# From one physical frame to the original local transporter
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

variable {α : Type} {Γ : Context α} {r : α → Task} {mail : Task → Bits}
    {b c : α → ℕ}

theorem fits {r : Task} (hr : r.Good) {c : ℕ}
    (hw : ∀ a, (machine mail).Visit r a → (mail a).length ≤ c) :
    (machine mail).Fits r (c + replyWidth (r.N.degree + r.S.b)) := by
  intro a h
  obtain ⟨_,hs,hd,_⟩ := inherited hr h
  have hx : a.N.degree + a.S.b ≤ r.N.degree + r.S.b := by
    exact Nat.add_le_add hd (congrArg Setup.b hs).le
  exact ⟨(hw a h).trans (Nat.le_add_right _ _),(a.bound hx).trans (Nat.le_add_left _ _)⟩

/-- No instruction is assumed for recursive transport. The only
interpreter needed is the one-frame computation, including its last
return. The request bound is precisely the one proved by the local
transport theorem. -/
theorem localSolve (good : ∀ i, (r i).Good)
    (frames : (machine mail).Handles Γ r)
    (input : Word Γ (fun i => mail (r i)))
    (degree : Num Γ (fun i => (r i).N.degree + (r i).S.b))
    (budget : Num Γ b) (headroom : ∀ i, (r i).S.reserve ≤ b i)
    (width : Num Γ c) (small : ∀ i a, (machine mail).Visit (r i) a → (mail a).length ≤ c i) :
    Word Γ (fun i => (r i).reply) := by
  exact frames.run input budget (fun i => ((r i).limit (good i)).trans (headroom i))
    (width.add (reply_width degree)) (fun i => fits (good i) (small i))
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

