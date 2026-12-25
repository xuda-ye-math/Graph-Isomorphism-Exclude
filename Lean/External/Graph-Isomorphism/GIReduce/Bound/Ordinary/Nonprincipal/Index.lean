module

public import GIReduce.Bound.Ordinary.Nonprincipal.First
public import GIReduce.Position.Batches.Mixed.Only

@[expose] public section

/-!
# Structural bounds on every branch of the table query

An ordinary request from a local equation has trivial top. The
projected table uses a subgroup of the original top. Consequently
both the index and the top order stay bounded by the current top
even if a previous step has enlarged it.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Position.Batches.Mixed

variable {d a : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c : Rules} {r : Rates}

def Covered (z : F.Request c) : Prop :=
  z.val.topLog ≤ F.topLog ∧ z.val.J.logIndex ≤ F.topLog

section Adapters

variable {G : Type} [Group G] {s : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} (T : Tables.Reduction r d)

theorem table_only (h : Table.Limits F c r R t)
    (ht : Nat.clog 2 (Nat.card G) ≤ F.topLog) : Only Covered (Table.run T h) := by
  apply Only.any_substitute
  intro w
  unfold Table.convert
  split
  · exact ⟨⟨(Table.topLog R w.val).le.trans ht,(Table.index R w.val).le.trans ht⟩,
      fun _ => trivial⟩
  trivial

theorem local_only {S : Table.Local.Split R} (h : Table.Local.Limits F c r S t)
    (ht : Nat.clog 2 (Nat.card S.top.range) = 0) : Only Covered (Table.Local.run T h) := by
  apply Only.any_substitute
  intro w
  unfold Table.Local.convert
  split
  · have ht' := ht.le.trans (Nat.zero_le F.topLog)
    exact ⟨⟨(S.topLog w.val).le.trans ht',(S.index w.val).le.trans ht'⟩,fun _ => trivial⟩
  trivial

end Adapters

open GI.Vector.Affine.Job

variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (hg : GammaHat d N.G) (hz : N.Bounds (Seed.orbitScale d a * (j.single hd).measure))
    (hl : Fintype.card P ≤ F.maxLog * Seed.orbitScale d a)
    (H : Support c r a j) (T : Tables.Reduction r d)
    {x : GI.Vector.Affine.Job N} (hs : N.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal N.action x.f)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

theorem solve_only : Only Covered (solve hg hz hl H T hs hn) := by
  simp only [solve,Only]
  cases (x.first hs hn).out with
  | inl => trivial
  | inr w =>
    exact local_only T (limits hg hz hl H (w.selected_small hs hn hz))
      (Table.Local.Split.allLocal_log _ _ _ _)

theorem fill_only {Q I α : Type} [DecidableEq I] {A : Q → Type} (initial : α)
    (call : I → Query A α) (l : List I) {P : Q → Prop} (h : ∀ i, Only P (call i)) :
    Only P (Collect.fill initial call l) := by
  induction l with
  | nil => trivial
  | cons i _ ih => exact (h i).bind (fun _ => ih.bind (fun _ => trivial))

end GI.Faithful.Ordinary.OrbitSolver
