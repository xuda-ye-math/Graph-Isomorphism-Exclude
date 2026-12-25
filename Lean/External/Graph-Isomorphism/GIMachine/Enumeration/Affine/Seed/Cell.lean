module

public import GIMachine.Quartic.Affine.Seed.Cell
public import GIMachine.Enumeration.Affine.Nonprincipal.Direct.Output
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# A local matrix cell from the ordered data of a seed
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.Enumeration

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x) {b : ℕ}
    (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)

include h hx

theorem enumerationChartCell (main : GI.CFSG.Factors) (hw : Num Γ (fun a => workScale (d a)))
    (hn : Num Γ (fun a => (service (w a) (aut a) (hs a) (ho a)).chart.n))
    (l : Loops Γ u x w (fun a => (service (w a) (aut a) (hs a) (ho a)).chart.map))
    (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Meet.tag
      ((service (w a) (aut a) (hs a) (ho a)).grid.cell (j a) (k a))) := by
  let C := fun a => (service (w a) (aut a) (hs a) (ho a)).chart
  apply (Nonprincipal.Direct.enumerationSolve main h (fun a => Origin (w a)) C
    (fun a => source (w a) (j a)) (fun a => target (w a) (k a)) hs ho hw hn
    h.localGens (h.localImages l) (h.sourceTest hx j hj) (h.targetTest hx j k hj hk)).congr
  intro a
  exact congrArg Meet.tag (grid_eq (w a) (aut a) (hs a) (ho a) (j a) (k a)).symm

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
