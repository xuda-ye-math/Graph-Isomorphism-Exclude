module

public import Isomorphism.LogSquared.PerfectRAM.Letters

@[expose] public section

/-! # Reading the marked disjoint action with inverse outer orientation -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker)
namespace Fields
variable {u : α → Source} (h : Fields Γ u) (main : GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (u i).s.x.d).P))
    (hd : Num Γ (fun i => (u i).s.x.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include h hp hd ha

theorem perm (g : ∀ i, (u i).stab (a i))
    (hg : Scan.Table Γ (fun i => (u i).embed (a i) (g i))) :
    Scan.Table Γ (fun i => (u i).perm main (a i) (g i)) := by
  refine Perfect.disjointWord (Γ := Γ) (I := fun i => (u i).Position (a i))
    (G := fun i => Equiv.Perm (Fin ((u i).alphabet main (a i))))
    (m := fun i => (u i).width (a i)) (n := fun i => (u i).alphabet main (a i))
    (fun i => (u i).rank (a i)) (fun _ => MonoidHom.id _)
    (fun i => (u i).chart main (a i) (g i)) (h.width a ha) (h.alphabet main hp hd a ha) ?_
  intro β Δ e r he j hj
  have h' := h.pull e r he
  let b := fun t => a (e t)
  have hb := ha.pull e r he
  let y := fun t => g (e t)
  have hy := hg.pull e r he
  have hs : Num Δ (fun t => ((u (e t)).row (b t) (j t)).val) := by
    apply (h'.original b hb (fun t => (u (e t)).rank (b t) (j t)) hj).congr
    exact fun t => congrArg Fin.val ((u (e t)).original_rank (b t) (j t))
  refine ⟨?_,h'.baseAction main (hp.pull e r he) (hd.pull e r he) b hb j hs y hy⟩
  apply (h'.move b hb j hs y hy).congr
  intro t
  exact congrArg (fun z => ((u (e t)).rank (b t) z).val)
    ((u (e t)).back main (b t) (y t) (j t)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
