module

public import GIReduce.Bound.Ordinary.Enlarge.Layer

@[expose] public section

/-!
# Bounding a restoration from ambient row estimates

The ambient row estimate has two independent inputs. A proper
supplement obeys the estimate itself. A full row obeys the estimate
after its perfect layer is killed. No selection of full rows is
required by the algorithm.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A : x.Side)

open GI.Height GI.Tasks GI.Faithful.Ordinary

noncomputable def ontoRow (i : Fin k) (hi : A.row i = ⊤) :
    A.presented.Source i ≃* x.Local i :=
  ((A.identify i).trans (MulEquiv.subgroupCongr hi)).trans Subgroup.topEquiv

variable [Finite G] (z : GeneratorCoset A.presented.grouped.P.hull)

theorem mass_bound :
    (A.presented.grouped.frame z).taskMass ≤ ∑ i, mass (x.Local i) := by
  apply A.presented.frame_mass_le
  intro i
  exact (mass.congr (A.identify i)).le.trans (mass.mono _)

omit [Finite G] in
theorem source_order (i : Fin k) : Nat.card (A.presented.Source i) ≤ Nat.card (x.Local i) :=
  (Nat.card_congr (A.identify i).toEquiv).le.trans (A.row i).card_le_card_group

theorem order_bound {M : ℕ} (h : ∀ i, Nat.clog 2 (Nat.card (x.Local i)) ≤ M) :
    (A.presented.grouped.frame z).maxLog ≤ M := by
  apply Finset.sup_le
  intro a _
  rcases subsingleton_or_nontrivial ((A.presented.grouped.frame z).Part a) with hs | hn
  · have he : Nat.card ((A.presented.grouped.frame z).Part a) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩
    rw [Frame.localLog,he]
    exact Nat.zero_le _
  obtain ⟨i,_,f,hf,_⟩ := A.presented.frame_minimal z a hn
  exact (Nat.clog_mono_right _
    ((Nat.card_le_card_of_surjective f hf).trans (A.source_order i))).trans (h i)

variable (b : ℝ)

def PaidAt (i : Fin k) : Prop :=
  (A.row i ≠ ⊤ → Nontrivial (A.row i) → potential (A.row i) ≤ b) ∧
  (A.row i = ⊤ → ∃ (D : Subgroup (x.Local i)) (_ : D.Normal), Group.IsPerfect D ∧
    (∀ N : Subgroup (x.Local i), N.Normal → N ≠ ⊥ → D ≤ N) ∧
    (Nontrivial (x.Local i ⧸ D) → potential (x.Local i ⧸ D) ≤ b))

theorem column_paid (h : ∀ i, A.PaidAt b i)
    (a : Fin (A.presented.grouped.frame z).m)
    (ha : Nontrivial ((A.presented.grouped.frame z).Part a)) :
    potential ((A.presented.grouped.frame z).Part a) ≤ b := by
  obtain ⟨i,_,f,hf,hk⟩ := A.presented.frame_minimal z a ha
  by_cases hi : A.row i = ⊤
  · obtain ⟨D,hn,hp,hm,hu⟩ := (h i).2 hi
    obtain ⟨q,hq⟩ := descend_core D (A.ontoRow i hi) hm f hf
      (fun K h₁ h₂ => hk K ⟨h₁,h₂⟩)
    exact (image_potential q hq ha).trans (hu hq.nontrivial)
  let e := A.identify i
  have hs : Nontrivial (A.presented.Source i) := hf.nontrivial
  exact (image_potential f hf ha).trans
    ((potential.congr e).le.trans ((h i).1 hi e.injective.nontrivial))

variable {j : Internal d} (F : Frame j)

theorem child_step (h : ∀ i, A.PaidAt (F.taskPotential - 1/2^15) i)
    (hm : 0 < (A.presented.grouped.frame z).taskMass) :
    Label.Step (A.presented.grouped.frame z).taskLabel F.taskLabel :=
  F.task_step _ hm (fun a ha => le_sub_iff_add_le.mp (A.column_paid z _ h a ha))

end GI.Faithful.Linked.Presented.Side
