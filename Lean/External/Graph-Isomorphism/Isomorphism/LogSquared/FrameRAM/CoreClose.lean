module

public import Isomorphism.LogSquared.FrameRAM.CoreData

@[expose] public section

/-! # One strict-gap answer suffices for a separated nonempty candidate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

abbrev StrictInput (v : Node) :=
  Gap (named v.v.P.L v.v.q.incl) (perm v.v.q.incl).toPerm.ker v.z.t

theorem tailStrict (v : Node) (c : GeneratorCoset v.H)
    (q : Request (v.names (v.ambient c)) (v.projection (v.ambient c)).ker v.z.t)
    (s : Seeds q.group) :
    (v.tailNode c q.group s).StrictInput := by
  intro H hp hN hn
  exact q.gap H hp (fun g hg => hN hg) hn

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    (z : ∀ i, GeneratorCoset (a i).H)
local notation "J" => (fun i => ambient (a i) (z i))

theorem Entry.fromStrict (h : Entry Γ a l) (p : PointsRead Γ a ys)
    {k : α → ℕ} (span : SpanRead Γ a l k) (hk : ∀ i, k i = 4*(a i).z.t)
    (hz : PermList Γ (fun i => (z i).generators.map (a i).act))
    (hr : Scan.Table Γ (fun i => (a i).act (z i).rep))
    (ok : ∀ i, (a i).safe (z i)) (nec : ∀ i, (a i).solutions ⊆ (z i).solutions)
    (next : ∀ (K : ∀ i, Subgroup (J i)) (s : ∀ i, Seeds (K i)),
      let b := fun i => (a i).tailNode (z i) (K i) (s i)
      Entry Γ b l → PointsRead Γ b ys → (∀ i, (b i).StrictInput) → Solved Γ b) :
    Solved Γ a := by
  obtain ⟨w,q,s,xw,nw,le,e,xs⟩ := h.candidate z p span hk hz ok
  let K := fun i => (q i).group
  obtain ⟨r,xr,er⟩ := next K s (h.descend z K s hr xs) (p.descend z K s)
    (fun i => tailStrict _ _ (q i) (s i))
  refine ⟨fun i => (a i).returnAnswer (z i) (w i) (K i) (r i),
    returnWord z w K r h.degree xw hr xr,?_⟩
  intro i
  exact (a i).restored (z i) (w i) (K i) (r i) (le i) (e i) (nec i)
    ((er i).trans ((a i).tailSolutions _ _ _))

end Node

end GI.LogSquared.FrameRAM
end
