module

public import Isomorphism.First.Quartic.LabelCells.Cell
public import Isomorphism.First.Quartic.LabelStack.Framed
public import GIMachine.First.Quartic.Restriction.Jobs

@[expose] public section

/-!
# The fragment rectangle in one ordered scan

The list of input pairs and the order of the returned frames are those of
tabulation. In particular no distinctness hypothesis is imposed on rows.
The same header also supplies the answer for an empty pair of sides.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Labels GI.Tables GI.Tables.Label
open GI.RAM.First.Quartic.LabelCells (start_word start_eq)
open GI.RAM.First.Quartic.Restriction (request cellJobs responses responses_tabulate)

universe u

theorem start {ι : Type u} (D : ι → Domain) :
    Transform (fun i => (D i).header) (fun i => (D i).wire (Orbit.start (D i).S.base)) := by
  intro α Γ e h
  obtain ⟨hn,_,hl⟩ := read_header (D := D ∘ e) h
  exact (start_word hn hl).congr (fun a => (start_eq (D (e a)).S.base).symm)

section
variable (D : Domain) {I J : Type} [DecidableEq I] [DecidableEq J] [DecidableEq D.H]
    {M K P Q : Subgroup D.H} (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J)
    (e : Refinement M K P Q)

abbrev rectangle :=
  tabulate (L.fragments e.reps) (B.fragments e.reps)
    (e.lower.cell D.S D.B.r D.B.t D.B.hd L B c)

theorem rectangle_log :
    (rectangle D L B c e).requests D.B.f =
      ((L.fragments e.reps).rows ×ˢ (B.fragments e.reps).rows).flatMap
        (fun uv => (e.lower.cell D.S D.B.r D.B.t D.B.hd L B c uv.1 uv.2).requests D.B.f) := by
  rw [rectangle,tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]

end

theorem cells {ι : Type u} (D : ι → Domain) {I J : ι → Type}
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (D i).H]
    {M K P Q : ∀ i, Subgroup (D i).H}
    (L : ∀ i, Side (D i).H (I i)) (B : ∀ i, Side (D i).H (J i))
    (c : ∀ i, Grid (D i).H (I i) (J i)) (e : ∀ i, Refinement (M i) (K i) (P i) (Q i))
    (hc : ∀ i, Small (D i).B.p (c i)) :
    Run (fun i => (D i).B)
      (fun i => cellJobs (D i).S.base (L i) (B i) (c i) (e i) (D i).header)
      (fun i => responses (D i).S.base ((L i).fragments (e i).reps) ((B i).fragments (e i).reps)
        ((rectangle (D i) (L i) (B i) (c i) (e i)).run (D i).B.f))
      (fun i => (rectangle (D i) (L i) (B i) (c i) (e i)).requests (D i).B.f) := by
  let jobs := fun i => ((L i).fragments (e i).reps).rows ×ˢ ((B i).fragments (e i).reps).rows
  let cmd := fun i => (e i).lower.cell (D i).S (D i).B.r (D i).B.t (D i).B.hd (L i) (B i) (c i)
  have one := cell (fun a : Run.Framed.Items jobs => D a.1)
    (I := fun a => I a.1) (J := fun a => J a.1) (P := fun a => P a.1)
    (fun a => L a.1) (fun a => B a.1) (fun a => c a.1) (fun a => (e a.1).lower)
    (fun a => a.2.val.1) (fun a => a.2.val.2) (fun a => hc a.1 _ _)
  have rows := Run.framed (B := fun i => (D i).B) jobs
    (fun i uv => pair (D i).header (request (D i).S.base (L i) (B i) (c i) (e i).lower uv.1 uv.2))
    (fun i uv => (D i).wire ((cmd i uv.1 uv.2).run (D i).B.f))
    (fun i uv => (cmd i uv.1 uv.2).requests (D i).B.f) one
  refine rows.congr (fun _ => rfl) ?_ (fun i => (rectangle_log (D i) (L i) (B i) (c i) (e i)).symm)
  intro i
  exact (responses_tabulate (D i).S.base ((L i).fragments (e i).reps)
    ((B i).fragments (e i).reps) (D i).B.f (cmd i)).symm

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
