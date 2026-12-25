module

public import Isomorphism.LogSquared.ReplayRAM.AssemblySize

@[expose] public section

/-! # Bound every call and supply the visible dialogue of its middle problem -/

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

theorem cell_size (x : Visit) (h : S.source.Active x) (p : Mid c w e x)
    (mem : p ∈ S.mids x h) (z : Row x p) : (S.cell x p z).1.length+1 ≤ S.room x ∧
    (S.cell x p z).2.length ≤ S.room x := by
  have k := S.allowed x h p mem z
  unfold room
  constructor
  · have a : (S.cell x p z).1.length ≤ 2*(S.phase x p z).N+1 := (S.phase x p z).body
    omega
  exact (GI.Quartic.Large.Whole.reply_size z.val _ ((site x p z).good S.proj S.f e S.good)
    ((le_max_right _ _).trans k)).trans (Nat.le_add_left _ _)

theorem playRows (visible : WholeJob.Visible S.family S.proj S.f e)
    (hj : ∀ i, (j i).val.Compact)
    (hp : Num Γ (fun i => scale (v i).d)) (hd : Num Γ (fun i => (v i).d))
    (hw : Word Γ (fun i => (S.middle (v i) (j i)).1)) :
    Plays Γ (fun i => (S.rows (v i) (j i)).map (S.cell (v i) (j i)))
      (fun i => (S.middle (v i) (j i)).2) := by
  let x : α → WholeJob := fun i => ⟨(v i).d,(v i).hd,(j i).val,hj i⟩
  have run := visible (fun i => (x i).deck S.family S.proj S.f e) (fun i => ⟨x i,rfl⟩)
    (hp.put.append (hd.put.append hw))
  refine run.congr (fun _ => rfl) ?_
  intro i
  exact congrArg (x i).j.encodeReply ((x i).same S.family S.proj S.f e)

end Assembly

end GI.LogSquared.Replay
end
