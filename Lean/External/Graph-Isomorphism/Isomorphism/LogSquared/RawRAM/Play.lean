module

public import Isomorphism.LogSquared.RawRAM.Valid

@[expose] public section

/-! # The affine cut recursion on an arbitrary served prefix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

variable {E : Rule} {v : α → Site} {extra : α → Bits}
    (f : ∀ i, Replies (v i).x.F (v i).x.hd)
    (s : ∀ i, Item (v i).x.F (v i).x.hd → Script)

set_option maxHeartbeats 750000 in
theorem play (impl : Effective E) (data : Data Γ v extra)
    (ok : ∀ i, Ready (v i) (f i) (s i) (extra i) E) :
    Plays Γ (fun i => log (v i) (f i) (s i)) (fun i => answer (v i) (f i)) := by
  intro β g w y b served hw
  choose pre rem tail split stop eq out using fun i => split_tape (served i)
  let z := fun i => session (v (g i)) (f (g i)) (s (g i)) (extra (g i)) (pre i) (rem i) (tail i)
  have h : ∀ i, (z i).Valid probe probeCost E :=
    fun i => valid (v (g i)) (f (g i)) (s (g i)) (extra (g i)) (pre i) (rem i) (tail i) (ok (g i)) (split i) (stop i)
  have ht : Word (Γ.reindex g) (fun i => tape (pre i) ++ tail i) := hw.congr eq
  have input : Word (Γ.reindex g) (fun i => (z i).r.input) :=
    writePair ((pack data).reindex g) (writePair (data.job.reindex g) ht)
  have done := Stream.compute probe probeCost z (show SmallProgram probe from two) impl h input
  apply done.congr
  intro i
  rw [out]
  exact result (v (g i)) (f (g i)) (s (g i)) (extra (g i)) (pre i) (rem i) (tail i)

end GI.LogSquared.Feedback.RawPlay
end
