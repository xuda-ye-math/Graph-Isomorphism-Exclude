module

public import Isomorphism.LogSquared.LocalRAM.Early
public import Isomorphism.LogSquared.LocalRAM.Relabel

@[expose] public section

/-!
# Splitting the late stage at its actual affine input

The layer supplies a particular list of correlated pairs. The affine
stage keeps that very list, including the chosen representatives.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful

namespace Late

variable (u : StageInput) (fee : ℕ) (f : u.F.RawLateAnswers u.ht u.hd)
    (s : u.F.RawLateJob u.ht u.hd → Script)

abbrev tree := u.F.rawLate u.ht u.hd fee
abbrev log := ((tree u fee).requests f).flatMap s
abbrev result := u.j.encodeReply ((tree u fee).run f)

def route : Route u true where
  fee := fee
  service := u.F.rawLayerAnswers u.ht u.hd f
  trace q := s (.layer q)

abbrev visited := (route u fee f s).path (route u fee f s).all
abbrev input := u.F.rawLateInput u.ht u.hd fee f
abbrev rest := (u.F.rawAffineTrace u.ht u.hd fee f).flatMap (fun q => s (.affine q))
abbrev output := (u.F.rawAffineTree u.ht u.hd fee f).run (u.F.rawAffineAnswers u.ht u.hd f)

theorem entry :
    input u fee f = singlePairs u.j u.hd ((route u fee f s).all.run (route u fee f s).service) := by
  erw [input,Frame.rawLateInput,Frame.latePairs,Query.run_bind]
  rfl

theorem split :
    log u fee f s = (route u fee f s).calls (route u fee f s).all ++ rest u fee f s := by
  erw [log,tree,Frame.rawLate_requests,Frame.rawLateTrace,Frame.latePairs_requests,
    List.flatMap_append,List.flatMap_map,List.flatMap_map]
  rfl

theorem result_eq :
    result u fee f = u.j.encodeReply (upperReply u.j u.hd (output u fee f)
      (u.F.partSlice (some false))) := by
  rw [result,tree,Frame.rawLate_run]

theorem layer_reached {q : (u.stage true).Job} (h : q ∈ visited u fee f s) :
    RawLateJob.layer q ∈ (tree u fee).requests f := by
  erw [tree,Frame.rawLate_requests,Frame.rawLateTrace,Frame.latePairs_requests]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨q,h,rfl⟩)

theorem affine_reached {q : GI.LogSquared.Affine.Raw.Item u.F u.hd}
    (h : q ∈ u.F.rawAffineTrace u.ht u.hd fee f) :
    RawLateJob.affine q ∈ (tree u fee).requests f := by
  rw [tree,Frame.rawLate_requests]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨q,h,rfl⟩)

variable {P : StageInput → Prop} (op : Operations P) (hx : Given Γ x)
    (ok : ∀ i, P (x i)) (cost : α → ℕ)
    (g : ∀ i, (x i).F.RawLateAnswers (x i).ht (x i).hd)
    (logs : ∀ i, (x i).F.RawLateJob (x i).ht (x i).hd → Script)

include op hx ok in
theorem replay
    (lower : Word Γ (fun i => ((x i).F.partSlice (some false)).generatorBits))
    (direct : Plays Γ (fun i => (route (x i) (cost i) (g i) (logs i)).trace .upper)
      (fun i => (x i).j.encodeReply ((route (x i) (cost i) (g i) (logs i)).service .upper)))
    (handlers : Handlers Γ (fun i => route (x i) (cost i) (g i) (logs i))
      (fun i => (route (x i) (cost i) (g i) (logs i)).all))
    (suffix : ∀ {β : Type} (k : β → α),
      Word (Γ.reindex k) (fun i => (x (k i)).sample.pairs
        (input (x (k i)) (cost (k i)) (g (k i)))) →
      Plays (Γ.reindex k) (fun i => rest (x (k i)) (cost (k i)) (g (k i)) (logs (k i)))
        (fun i => (x (k i)).sample.pairs (output (x (k i)) (cost (k i)) (g (k i))))) :
    Plays Γ (fun i => log (x i) (cost i) (g i) (logs i))
      (fun i => result (x i) (cost i) (g i)) := by
  let r := fun i => route (x i) (cost i) (g i) (logs i)
  have run := Pass.stage (p := r) op hx ok direct handlers
  refine Plays.congr (Plays.bind run (r := fun i => rest (x i) (cost i) (g i) (logs i))
    (v := fun i => result (x i) (cost i) (g i)) ?_)
    (fun i => (split (x i) (cost i) (g i) (logs i)).symm) (fun _ => rfl)
  intro β k hw
  have affine := suffix k (hw.congr fun i => by
    rw [entry (x (k i)) (cost (k i)) (g (k i)) (logs (k i))]
    exact (x (k i)).single_answer _)
  refine Plays.finish affine ?_
  intro δ j answer
  let a := k ∘ j
  exact (upper (hx.reindex a) (fun i => (x (a i)).F.partSlice (some false))
    (lower.reindex a) (fun i => output (x (a i)) (cost (a i)) (g (a i))) answer).congr
    (fun i => (result_eq (x (a i)) (cost (a i)) (g (a i))).symm)

end Late

end GI.LogSquared.Feedback.Pass
end
