module

public import GIReduce.Bound.LogSquared.Marks.Reset
public import GIReduce.Bound.Ordinary.Enlarge.Children

@[expose] public section

/-!
# Descent for the first restoration on the restricted display

A proper row retains its old potential. A full row is identified
with the old ambient row before taking the perfect quotient.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.LogSquared.Wide.Track
variable {F} {e a : ℕ} {u v : Internal d} {R : Frame u} {H : Frame v}

open GI.Faithful.Linked
variable (main : GI.CFSG) (x : F.RowSource) (h : x.Contains false)
    (A : (x.presented false).Side) (ha : x.Aligned false A)
    (z : GeneratorCoset (side false x A).presented.grouped.P.hull)


theorem transfer {G Q : Type} [Group G] [Group Q] [Finite G] {m s k n l : ℕ}
    {u : Presented d m s k n G Q} {v : Presented d m s k l G Q}
    (U : u.Side) (V : v.Side) (p : ∀ i, v.Local i ≃* u.Local i)
    (r : ∀ i, V.row i ≃* U.row i) (w : GeneratorCoset V.presented.grouped.P.hull)
    (paid : ∀ i, U.PaidAt (F.taskPotential - 1/2^15) i)
    (hm : 0 < (V.presented.grouped.frame w).taskMass) :
    Tasks.Label.Step (V.presented.grouped.frame w).taskLabel F.taskLabel := by
  apply F.task_step _ hm
  intro a ha'
  apply le_sub_iff_add_le.mp
  obtain ⟨i,_,f,hf,hk⟩ := V.presented.frame_minimal w a ha'
  have hc := Nat.card_congr (r i).toEquiv
  have ht : V.row i = ⊤ ↔ U.row i = ⊤ := by
    constructor
    · intro hi
      apply Subgroup.eq_top_of_card_eq
      rw [← hc,hi,Subgroup.card_top]
      exact Nat.card_congr (p i).toEquiv
    intro hi
    apply Subgroup.eq_top_of_card_eq
    rw [hc,hi,Subgroup.card_top]
    exact (Nat.card_congr (p i).toEquiv).symm
  by_cases hi : V.row i = ⊤
  · obtain ⟨D,hn,hp,hmin,hu⟩ := (paid i).2 (ht.mp hi)
    obtain ⟨q,hq⟩ := descend_core D ((V.ontoRow i hi).trans (p i))
      hmin f hf (fun K h₁ h₂ => hk K ⟨h₁,h₂⟩)
    exact (image_potential q hq ha').trans (hu hq.nontrivial)
  have hs : Nontrivial (V.presented.Source i) := hf.nontrivial
  let e := (V.identify i).trans (r i)
  exact (image_potential f hf ha').trans
    ((potential.congr e).le.trans ((paid i).1 (mt ht.mpr hi) e.injective.nontrivial))

include main h ha in
theorem step (hm : 0 < ((side false x A).presented.grouped.frame z).taskMass) :
    Tasks.Label.Step ((side false x A).presented.grouped.frame z).taskLabel F.taskLabel :=
  transfer A (side false x A) (localEquiv false x) (fun i => sideEquiv false x i A) z
    (x.paid_source false h A
      (fun i => x.preserves main.factors main.outer_estimates false i _)
      (fun i => x.first_side_classified main.factors main.outer_estimates i h A ha)) hm

end GI.LogSquared.Marks
end
