module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyCell

@[expose] public section

/-! # Inline the projection service while retaining every row request -/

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

variable {α : Type} {Γ : Formula.Context α} {v : α → Visit}
    {j : ∀ i, Mid c w e (v i)}

def tests (x : Visit) (p : Mid c w e x) := (S.commands x p).map (describe S.source x)

theorem playMiddle (visible : WholeJob.Visible S.family S.proj S.f e)
    (h : ∀ i, S.source.Active (v i)) (mem : ∀ i, j i ∈ S.mids (v i) (h i))
    (hp : Num Γ (fun i => scale (v i).d)) (hd : Num Γ (fun i => (v i).d))
    (hn : Num Γ (fun i => (v i).size))
    (hw : Word Γ (fun i => (S.middle (v i) (j i)).1)) :
    Plays Γ (fun i => S.tests (v i) (j i))
      (fun i => (S.middle (v i) (j i)).2) := by
  have bound := fun i => S.compact (v i) (h i) (j i) (mem i)
  have data : Num Γ (fun i => (j i).val.degree) := (readNat hw).1
  have r := Cap.fixed_power ((hd.add (Num.const Γ 2)).add data) S.family.m
  refine (Splice.useAll (u := fun i => (S.middle (v i) (j i)).2)
    (fun i => S.rows (v i) (j i)) (fun i => S.cell (v i) (j i))
    (fun i => S.tags (v i) (j i)) (S.readRoom hp hn) r ?_ ?_ ?_ ?_ ?_).congr ?_ (fun _ => rfl)
  · intro i
    have a := (S.middle_size _ _ _ (mem i)).2
    unfold room
    omega
  · exact fun i z _ => S.cell_size _ _ _ (mem i) z
  · exact fun i => S.row_count _ _ (bound i).2.1
  · intro β Δ g inc
    exact S.playRows (v := v ∘ g) (j := fun i => j (g i)) visible
      (fun i => (bound (g i)).2.1) (hp.weaken inc) (hd.weaken inc) (hw.weaken inc)
  · intro β Δ g inc z _ hw'
    exact S.playCell (v := v ∘ g) (j := fun i => j (g i)) z (hn.weaken inc) hw'
  · intro i
    rw [tests,commands,List.map_flatMap]
    rfl

end Assembly

end GI.LogSquared.Replay
end
