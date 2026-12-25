module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Action
public import GIMachine.First.Affine.Chart.Letters.Decode

@[expose] public section

/-!
# Lifting the normalizer calculation to the original faithful group

Conjugation upstairs computes the automorphism used by the letter decoder.
The calculation remains available inside each subcomputation of that decoder.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Chief.Recovered

open Formula First First.Affine.Chart First.Direct.Coordinate

namespace Case

variable (x : Case) (hs : ¬ x.small)

theorem turn_project (g : x.t.J.cover.group) (hf : x.seed.moved g = x.seed.T)
    (y : x.seed.K) : (x.frame hs).π (turnLift x.seed g hf y) =
      Transport.turn x.seed g hf ((x.frame hs).π y) :=
  Subtype.ext (x.context.move_project g y.val)

theorem frame_point (y : x.seed.K) :
    (x.frame hs).act y = x.context.base.action y.val.val := by
  rw [frame_act]
  rfl

end Case

variable {α : Type} {Γ : Context α} (x : α → Case)
    (hs : ∀ i, ¬ (x i).small) (g : ∀ i, (x i).t.J.cover.group)
    (hg : Scan.Table Γ (fun i => (x i).context.base.action (g i)))
    (hf : ∀ i, (x i).seed.moved (g i) = (x i).seed.T)

include hg

theorem lifted (hn : Num Γ (fun i => (x i).t.J.degree)) :
    Letters.Lifted Γ (fun i => (x i).frame (hs i))
      (fun i => turnLift (x i).seed (g i) (hf i)) := by
  intro β Δ e r hr y hy
  have n := hn.pull e r hr
  have t : Scan.Table Δ (fun i => (x (e i)).context.base.action (g (e i))) := Word.pull hg e r hr
  let z : ∀ i, (x (e i)).seed.K := y
  have v : Scan.Table Δ (fun i => (x (e i)).context.base.action (z i).val.val) := by
    apply Word.congr hy
    intro i
    exact congrArg (Codec.permutation _).put ((x (e i)).frame_point (hs (e i)) (z i))
  apply Word.congr (((t.inv n).mul v n).mul t n)
  intro i
  exact congrArg (Codec.permutation _).put
    (((x (e i)).frame_point (hs (e i)) _).trans
      (lift_action (x (e i)).seed (g (e i)) (hf (e i)) (z i))).symm

theorem decode (h : Letters.Ready Γ (fun i => (x i).frame (hs i))) :
    Scan.Table Γ (fun i => ((x i).frame (hs i)).perm
      (Transport.turn (x i).seed (g i) (hf i))) :=
  h.decode (fun i => Transport.turn (x i).seed (g i) (hf i))
    (fun i => turnLift (x i).seed (g i) (hf i))
    (fun i => (x i).turn_project (hs i) (g i) (hf i))
    (lifted x hs g hg hf h.size)

end GI.RAM.QuarticProjection.Inflation.Chief.Recovered
