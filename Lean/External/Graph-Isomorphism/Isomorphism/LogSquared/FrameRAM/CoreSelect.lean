module

public import Isomorphism.LogSquared.FrameRAM.CoreBuild

@[expose] public section

/-! # One gap request without a perfect-join algorithm or a global Sylow oracle -/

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

variable {l : ∀ i, List (a i).v.P.I}

open Support

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
variable {ys : ∀ i, List (a i).Y} (J : ∀ i, Subgroup (a i).H)
    (s : ∀ i, List (J i)) {k : α → ℕ} (span : SpanRead Γ a l k) (hk : ∀ i, k i = 4*(a i).z.t)
    (hs : ∀ i, listGroup (s i) = ⊤)
    (xs : PermList Γ (fun i => (s i).map ((a i).repr (J i))))
    (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (L : ∀ i, Subgroup (J i)) (hl : ∀ i, (a i).nucleus (J i) ≤ L i)
    (test : RowScan.Test (fun i => (a i).repr (J i)) L Γ)

include h p span hk hs xs hl test

theorem Entry.select :
    ∃ w : ∀ i, List (J i),
    ∃ q : ∀ i, Request ((a i).names (J i)) ((a i).projection (J i)).ker (a i).z.t,
    ∃ seeds : ∀ i, Seeds (q i).group,
      PermList Γ (fun i => (w i).map ((a i).repr (J i))) ∧
      (∀ i, (listGroup (w i)).Normal) ∧ (∀ i, listGroup (w i) ≤ L i) ∧
      (∀ i, listGroup (w i) ⊔ (q i).group = ⊤) ∧
      PermList Γ (fun i => (seeds i).entries.map (((a i).repr (J i)).comp (q i).group.subtype)) := by
  obtain ⟨w,xw,nw,le,hw⟩ := h.buildCore J s span hk hs xs p L hl test
  let d := fun i => (a i).silentRows (J i) (ys i) (s i)
  have hd := fun i => (a i).silent_eq (J i) (ys i) (s i) (p.full i) (hs i)
  obtain ⟨q,y,e,r⟩ := h.request J s d w span hk hs hd hw nw xs (p.rows h.degree J s xs) xw
  exact ⟨w,q,y,xw,nw,le,e,r⟩

end Node

end GI.LogSquared.FrameRAM
end
