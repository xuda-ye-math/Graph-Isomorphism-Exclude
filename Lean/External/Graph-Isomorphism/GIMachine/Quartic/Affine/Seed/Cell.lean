module

public import GIMachine.Quartic.Affine.Seed.Comparison
public import GIMachine.Quartic.Affine.Seed.Local
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Output
public import GIReduce.Vector.Affine.Assembly.Match

@[expose] public section

/-!
# A local matrix cell from the ordered data of a seed

The same stabilizer generators are used in the original numbering
and in the chart. The two displacement tests are computed in the
ambient vector space and give precisely the component comparisons.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.Quartic

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

variable {b : ℕ} (aut : GI.Simple.ExceptionalAut.{0} d b)
    (hs : M.action.Simple) (ho : ¬ Principal M.action x.f)

abbrev service := w.directService (Origin w) aut hs ho

theorem grid_eq (j k : w.Row) :
    (service w aut hs ho).grid.cell j k =
      ((service w aut hs ho).chart.directSolve hs ho (source w j) (target w k)).answer := by
  rw [Job.Seed.Service.grid_eq,Job.Seed.Service.atPair]
  exact congrArg (fun z => z.answer)
    (w.directService_run (Origin w) aut hs ho (source w j) (target w k))

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x) {b : ℕ}
    (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)

include h hx

theorem cell (hw : Num Γ (fun a => workScale (d a)))
    (hn : Num Γ (fun a => (service (w a) (aut a) (hs a) (ho a)).chart.n))
    (l : Loops Γ u x w (fun a => (service (w a) (aut a) (hs a) (ho a)).chart.map))
    (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Meet.tag
      ((service (w a) (aut a) (hs a) (ho a)).grid.cell (j a) (k a))) := by
  let C := fun a => (service (w a) (aut a) (hs a) (ho a)).chart
  apply (Nonprincipal.Direct.solve h (fun a => Origin (w a)) C
    (fun a => source (w a) (j a)) (fun a => target (w a) (k a)) hs ho hw hn
    h.localGens (h.localImages l) (h.sourceTest hx j hj) (h.targetTest hx j k hj hk)).congr
  intro a
  exact congrArg Meet.tag (grid_eq (w a) (aut a) (hs a) (ho a) (j a) (k a)).symm

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
