module

public import Isomorphism.LogSquared.FrameRAM.RadicalVisit

@[expose] public section

/-! # Charge the path induced by the selected transition and stop after failure -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections FrameTree.Levels
namespace RadicalPass
variable {a : α → Job} {b : α → ℕ}

abbrev Route (a : Job) (b : ℕ) := ∀ (j : Fin a.limit) (q : a.State j.val), a.Visit b j q

namespace Route

variable (f : ∀ i, Route (a i) (b i))

abbrev next (i : α) (j : Fin (a i).limit) (q : (a i).State j.val) :=
  (f i j q).after

abbrev reached (i : α) := BoundedPass.path (N := fun i => (a i).limit)
  (S := fun i => (a i).State) (fun i => (a i).initial) (next f) i

abbrev last (i : α) := (a i).done (reached f i (a i).limit le_rfl)

abbrev seen (i : α) (j : Fin (a i).limit) :=
  f i j (reached f i j.val j.isLt.le)

def sizes (i : α) (j : Fin (a i).limit) :=
  (seen f i j).calls.map fun v => v.v.d

def dims (i : α) := Ledger.entries (sizes f i) (a i).limit le_rfl

theorem price (i : α) :
    squares (dims f i) ≤ (b i+4) * (finrank (a i).K (a i).V)^2 ∧
      ∀ n ∈ dims f i, n ≤ finrank (a i).K (a i).V :=
  Ledger.total (a i).A (a i).V (a i).K (sizes f i)
    (fun j => ⟨(seen f i j).price,(seen f i j).bound⟩)

theorem quiet (i : α) {j m : ℕ} (h : j ≤ m) (hm : m ≤ (a i).limit)
    (he : (reached f i j (h.trans hm)).answer = none) :
    Ledger.entries (sizes f i) m hm = Ledger.entries (sizes f i) j (h.trans hm) ∧
      (reached f i m hm).answer = none := by
  induction h with
  | refl => exact ⟨rfl,he⟩
  | @step k h ih =>
    obtain ⟨hs,hq⟩ := ih (Nat.le_of_succ_le hm) he
    obtain ⟨e,g⟩ := (seen f i ⟨k,hm⟩).frozen hq
    constructor
    · rw [Ledger.entries,hs,sizes,g,List.map_nil,List.append_nil]
    · exact e

end Route

end RadicalPass

end GI.LogSquared.FrameRAM
end
