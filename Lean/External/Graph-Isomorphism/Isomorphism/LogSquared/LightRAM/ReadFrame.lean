module

public import Isomorphism.LogSquared.LightRAM.Change
public import Isomorphism.LogSquared.LightRAM.Encode

@[expose] public section

/-! # Recover both directions of each current basis inclusion -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}


namespace Job

variable (j : Job)

def basisMap := j.frame.comp j.N.b.equivFun.symm.toLinearMap

theorem injective_basisMap (h : Function.Injective j.frame) : Function.Injective j.basisMap :=
  h.comp j.N.b.equivFun.symm.injective

theorem basisMap_apply (v : j.N.V) : j.basisMap (j.N.b.equivFun v) = j.frame v :=
  congrArg j.frame (j.N.b.equivFun.symm_apply_apply v)

theorem basisMap_axis (i : Fin j.N.n) :
    j.basisMap (Pi.basisFun j.B.F (Fin j.N.n) i) = j.frame (j.N.b i) := by
  rw [← j.basisMap_apply (j.N.b i)]
  exact congrArg j.basisMap (by
    ext k
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm])

abbrev atRoot (v : j.N.V) := Elimination.row (j.probes j.dim) (j.frame v)

end Job

namespace Wire

variable (h : Wire Γ x) (field : Nonunit.Visible Γ (fun i => (x i).B.e))
    (d : Num Γ (fun i => (x i).dim)) (inj : ∀ i, Function.Injective (x i).frame)
include h

theorem basisImages : Word Γ (fun i => Elimination.rows ((x i).probes (x i).dim)
    (List.ofFn fun j => (x i).basisMap (Pi.basisFun (x i).B.F (Fin (x i).N.n) j))) := by
  simp only [Job.basisMap_axis]
  exact h.images

include field d inj

theorem fromRoot (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).atRoot (v i))) :
    Word Γ (fun i => (x i).vector (v i)) :=
  FrameRows.recover (fun i => (x i).basisMap)
    (fun i => (x i).injective_basisMap (inj i)) field d h.basisImages
    (fun i => (x i).N.b.equivFun (v i)) (hv.congr fun i =>
      congrArg (Elimination.row ((x i).probes (x i).dim)) ((x i).basisMap_apply (v i)).symm)

theorem toRoot (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).atRoot (v i)) :=
  (FrameRows.send (fun i => (x i).basisMap)
    (fun i => (x i).injective_basisMap (inj i)) field d h.basisImages
    (fun i => (x i).N.b.equivFun (v i)) hv).congr fun i =>
      congrArg (Elimination.row ((x i).probes (x i).dim)) ((x i).basisMap_apply (v i))

end Wire

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
