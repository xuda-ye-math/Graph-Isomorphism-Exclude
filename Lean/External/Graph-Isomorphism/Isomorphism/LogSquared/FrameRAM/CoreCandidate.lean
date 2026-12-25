module

public import Isomorphism.LogSquared.FrameRAM.CoreSource

@[expose] public section

/-! # A separated candidate gives one charged strict-gap request -/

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

variable (v : Node) (c : GeneratorCoset v.H)
abbrev ambient := listGroup c.generators
abbrev safe := Separated v.v.q.task v.left c (v.names (ambient v c))
  (v.projection (ambient v c)).ker v.z.t

theorem safe_le (h : v.safe c) :
    v.nucleus (v.ambient c) ≤ v.keep (v.ambient c) := by
  refine (Passive.join_le _ _ _).mpr fun P hp hP g hg => ?_
  exact (v.keep_iff _ _).mpr (h P hp hP g hg)

abbrev groupRows := asMembers (v.ambient c) c.generators rfl

variable {ys : ∀ i, List (a i).Y} {l : ∀ i, List (a i).v.P.I}
    (z : ∀ i, GeneratorCoset (a i).H)
local notation "J" => (fun i => ambient (a i) (z i))

theorem Entry.candidate (h : Entry Γ a l) (p : PointsRead Γ a ys)
    {k : α → ℕ} (span : SpanRead Γ a l k) (hk : ∀ i, k i = 4*(a i).z.t)
    (hz : PermList Γ (fun i => (z i).generators.map (a i).act))
    (ok : ∀ i, (a i).safe (z i)) :
    ∃ w : ∀ i, List (J i),
    ∃ q : ∀ i, Request ((a i).names (J i)) ((a i).projection (J i)).ker (a i).z.t,
    ∃ seeds : ∀ i, Seeds (q i).group,
      PermList Γ (fun i => (w i).map ((a i).repr (J i))) ∧
      (∀ i, (listGroup (w i)).Normal) ∧ (∀ i, listGroup (w i) ≤ (a i).keep (J i)) ∧
      (∀ i, listGroup (w i) ⊔ (q i).group = ⊤) ∧
      PermList Γ (fun i => (seeds i).entries.map (((a i).repr (J i)).comp (q i).group.subtype)) := by
  have xs : PermList Γ (fun i => ((a i).groupRows (z i)).map ((a i).repr (J i))) := by
    apply Word.congr hz
    intro i
    simp only [groupRows,asMembers,List.map_map]
    exact congrArg (Codec.permutation _).list.put
      (List.attach_map_val (l := (z i).generators) (f := ⇑(a i).act)).symm
  exact h.select J (fun i => (a i).groupRows (z i)) span hk
    (fun i => asMembers_generated _ _ _) xs p (fun i => (a i).keep (J i))
    (fun i => (a i).safe_le _ (ok i)) (h.toData.keeps J)

end Node

end GI.LogSquared.FrameRAM
end
