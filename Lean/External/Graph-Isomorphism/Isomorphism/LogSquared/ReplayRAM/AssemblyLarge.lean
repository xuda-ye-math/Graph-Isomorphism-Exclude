module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyOuter

@[expose] public section

/-! # Compile the complete chronological trace of a large instance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)
open GI.RAM.First.Image
open GI.Quartic.Large.Whole

theorem play (cuttable : S.CutVisible) (visible : WholeJob.Visible S.family S.proj S.f e) :
    S.path.Large := by
  intro α Γ v h hp hd hw
  have hn : Num Γ (fun i => (v i).size) := (readNat hw).1
  have n := hn.add (Num.const Γ 2)
  have room := (S.readExtent hn).add (Cap.fixed_power n 5)
  refine (Splice.useAll
    (u := fun i => (v i).j.encodeReply ((S.cut (v i) (h i)).run (S.result (v i))))
    (fun i => S.mids (v i) (h i)) (fun i => S.middle (v i)) (fun i => S.tests (v i))
    room (Cap.fixed_power n S.r) (fun i => S.max_answer _ (h i)) ?_ (fun i => S.count _ (h i))
    ?_ ?_).congr ?_ ?_
  · intro i j hj
    have a := S.middle_size (v i) (h i) j hj
    exact ⟨a.1.trans (Nat.le_add_right _ _),a.2.trans (Nat.le_add_right _ _)⟩
  · intro β Δ g inc
    exact cuttable (v ∘ g) (fun i => h (g i)) (hp.weaken inc) (hd.weaken inc) (hw.weaken inc)
  · intro β Δ g inc j hj r
    exact S.playMiddle (v := v ∘ g) (j := j) visible (fun i => h (g i))
      hj (hp.weaken inc) (hd.weaken inc) (hn.weaken inc) r
  · intro i
    rw [← genuine,path]
    dsimp only
    rw [List.map_flatMap]
    rfl
  · intro i
    rw [S.finish]

end Assembly

end GI.LogSquared.Replay
end
