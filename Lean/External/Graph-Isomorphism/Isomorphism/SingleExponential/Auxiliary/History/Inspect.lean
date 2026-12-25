module

public import Isomorphism.SingleExponential.Auxiliary.History.Trial

@[expose] public section

/-!
# Branches of a common projection

Expose either the ordered question on the original space or the
identity unit and ordered lifts of the new history.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.SingleExponential.History

structure Accepted {α : Type} (Γ : Formula.Context α) (q : α → Port)
    (u : ∀ i, (q i).Point) (o : ∀ i, (u i).Origin) : Prop where
  unit : Word Γ (fun i => (q i).vec (o i).unit.val)
  lifts : Word Γ (fun i => (q i).rows (o i).lifts.rows)

theorem Accepted.reindex {α β : Type} {Γ : Formula.Context α}
    {q : α → Port} {u : ∀ i, (q i).Point} {o : ∀ i, (u i).Origin}
    (h : Accepted Γ q u o) (e : β → α) :
    Accepted (Γ.reindex e) (fun i => q (e i)) (fun i => u (e i)) (fun i => o (e i)) :=
  ⟨h.unit.reindex e,h.lifts.reindex e⟩

namespace Test

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Port} {u : ∀ i, (q i).Point} (h : Test Γ q u)
include h

theorem by_inspect {S : ∀ i, Set (q i).G} (e : ∀ i, (u i).covers (S i))
    {out : α → Bits}
    (miss : ∀ {β : Type} (f : β → α)
      (b : ∀ j, Branch (q (f j)).A (q (f j)).R.x (S (f j)) (q (f j)).n),
      (∀ j, (u (f j)).inspect (e (f j)) = .inl (b j)) →
      Word (Γ.reindex f) (fun j => (q (f j)).signal (b j).target) →
      Correction (Γ.reindex f) (fun j => (q (f j)).b) (fun j => (b j).basis.2) →
      Word (Γ.reindex f) (fun j => out (f j)))
    (hit : ∀ {β : Type} (f : β → α) (o : ∀ j, (u (f j)).Origin),
      (∀ j, (u (f j)).inspect (e (f j)) = .inr (o j)) →
      Accepted (Γ.reindex f) (fun j => q (f j)) (fun j => u (f j)) o →
      Word (Γ.reindex f) (fun j => out (f j))) : Word Γ out := by
  apply cases_word h.accepted
  · let f := @Subtype.val α (fun i => (u i).accepts)
    have a : ∀ j, ∃ o, (u (f j)).trial = Supports.Trial.pass o := fun j =>
      GI.Auxiliary.SingleExponential.History.accepted
        (q (f j)).f.support _ (q (f j)).f.full (u (f j)).reader j.property
    choose o ho using a
    exact hit f o (fun j => (u (f j)).success _ _ (ho j))
      ⟨(h.reindex f).unit o ho,(h.reindex f).lifts o ho⟩
  let f := @Subtype.val α (fun i => ¬ (u i).accepts)
  choose m hm using fun j =>
    failed (q (f j)).f.support _ (q (f j)).f.full (u (f j)).reader j.property
  exact miss f (fun j => (u (f j)).question (e (f j)) (m j))
    (fun j => (u (f j)).failure _ _ (hm j)) (h.target.reindex f) (h.pull.reindex f)

end Test

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
