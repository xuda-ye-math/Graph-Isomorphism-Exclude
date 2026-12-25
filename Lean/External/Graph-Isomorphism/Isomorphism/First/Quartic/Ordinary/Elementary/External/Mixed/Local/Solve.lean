module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Budget

@[expose] public section

/-!
# Instantiating the stack with the charged request count
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

open GI.Quartic GI.Bound.CurrentTop

variable {α : Type} {Γ : Context α} {r : α → Task} {mail : Task → Bits}
    {m d c : α → ℕ}

/-- The constant in the group-order estimate is fixed for the whole
family. No exponent depends on the instance or the number of slots. -/
theorem solve (good : ∀ i, (r i).Good) (old : ∀ i, (r i).S.policy = none)
    (frames : (machine mail).Handles Γ r) (input : Word Γ (fun i => mail (r i)))
    (degree : Num Γ (fun i => (r i).N.degree + (r i).S.b))
    (hd : ∀ i, 5 ≤ d i) (hw : Num Γ (fun i => workScale (d i))) (hm : Num Γ m)
    (hs : Num Γ (fun i => (r i).S.s)) (hℓ : Num Γ (fun i => (r i).S.ℓ))
    (hs' : ∀ i, 2 ^ (r i).S.s ≤ m i) (k : ℕ) (hk : ∀ i, (r i).S.ℓ ≤ k * eta (d i))
    (width : Num Γ c) (small : ∀ i a, (machine mail).Visit (r i) a → (mail a).length ≤ c i) :
    Word Γ (fun i => (r i).reply) :=
  localSolve good frames input degree (prices hd hw hm hs hℓ hs' k hk).requests
    (fun i => by rw [Setup.reserve,old i]; exact le_rfl) width small
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

