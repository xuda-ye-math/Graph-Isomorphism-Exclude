module

public import GIMachine.Quartic.Affine.Height.Trials.Node
public import GIMachine.Quartic.Affine.Height.Rates.Interface
public import GIMachine.Quartic.Affine.Recognize.Maximal
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
public import GIMachine.First.Atom.Result

@[expose] public section

/-!
# The generator data in a trial

The residual is the stable derived group inside the selected maximal
subgroup. The two piece computations are used only on a nontrivial
residual. Each restricted domain inherits exactly the same permutation
numbering, so the subgroup inclusions add no permutation data.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node

open Formula Image Atom GI.Service
open GI.RAM.First.Affine.Chart.Locate.Subgroup

variable {α : Type} {Γ : Context α} (f : α → Node)
    (hn : Num Γ (fun a => (f a).v.n))

private theorem residual_map (z : Node) :
    z.residual.val.map z.lower.act =
      (NormalList.derived z.upper.D.ρ z.upper.D.points z.gens
        (Fintype.card z.upper.X ^ 2)).map z.upper.act := by
  unfold residual GI.Tables.Fixed.Recognition.stable
  dsimp only
  exact Route.visible_full z.upper _ _ _

include hn

theorem maximal_list (hg : Shown Γ (fun a => (f a).v) (fun a => (f a).s)) :
    Shown Γ (fun a => (f a).v) (fun a => (f a).t) :=
  maximalComputer (fun a => (f a).v) (fun a => (f a).s) (fun a => (f a).hs) hn hg

theorem residual_list (ht : Shown Γ (fun a => (f a).v) (fun a => (f a).t)) :
    Shown Γ (fun a => (f a).lower) (fun a => (f a).residual.val) := by
  have top : Shown Γ (fun a => (f a).upper) (fun a => (f a).gens) :=
    Word.congr ht fun a => congrArg (Codec.permutation (f a).v.n).list.put
      (Route.visible_full (f a).v (f a).M (f a).t rfl).symm
  have h := stableComputer (fun a => (f a).upper) (fun a => (f a).gens)
    (fun _ => fullList_eq _ _ _) hn top
  exact Word.congr h fun a => congrArg (Codec.permutation (f a).v.n).list.put
    (residual_map (f a)).symm

theorem child_list (h : ∀ a, (f a).descend)
    (hr : Shown Γ (fun a => (f a).lower) (fun a => (f a).residual.val)) :
    Shown Γ (fun a => ((f a).child (h a)).v) (fun a => ((f a).child (h a)).s) := by
  let : ∀ a, Nontrivial (f a).lower.G := fun a => (f a).residual_nontrivial (h a)
  have first := Atom.pieces (fun a => (f a).lower) (fun a => (f a).residual.val)
    (fun a => (f a).residual.property.1) hn hr
  have middle : Shown Γ (fun a => (f a).middle (h a)) (fun a => (f a).middleGens (h a)) := by
    apply Word.congr first
    intro a
    let t := (f a).first (h a)
    exact congrArg (Codec.permutation (f a).v.n).list.put
      (Route.visible_full (f a).lower t.sub t.gens t.generated).symm
  let : ∀ a, Nontrivial ((f a).middle (h a)).G :=
    fun a => ((f a).first (h a)).sub.nontrivial_iff_ne_bot.mpr ((f a).first (h a)).ne
  have second := Atom.pieces (fun a => (f a).middle (h a)) (fun a => (f a).middleGens (h a))
    (fun _ => fullList_eq _ _ _) hn middle
  apply Word.congr second
  intro a
  let t := (f a).second (h a)
  exact congrArg (Codec.permutation (f a).v.n).list.put
    (Route.visible_full ((f a).middle (h a)) t.sub t.gens t.generated).symm

end GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node
