module

public import Isomorphism.SingleExponential.Auxiliary.Double.ProbeStep
public import Isomorphism.SingleExponential.Auxiliary.Double.Program

@[expose] public section

/-!
# A batch of comparisons on fewer letters

Every request is a new problem with an empty history. Its degree is at
most three quarters of the degree of the parent and its charged dimension
grows by at most the allowed exponential factor. The number of requests is
at most the fresh limit of the parent. The replies are read using their
original indices and combined by the caller.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

/-- A family of comparisons on fewer letters with a common continuation. -/
structure Fresh (w : Site) (c : ℕ) where
  positive : 0 < w.j.degree
  n : ℕ
  count : n ≤ 2 ^ (c * w.j.degree)
  job : Fin n → Job
  smaller : ∀ j, 4 * (job j).degree ≤ 3 * w.j.degree
  small : ∀ j, (job j).dimension ≤ 2 ^ (c * w.j.degree) * w.j.dimension
  compact : ∀ j, (job j).env ≤ w.j.env
  back : (∀ j, (job j).q.Reply) → w.x.Restriction

namespace Fresh

variable {c : ℕ} {w : Site} (s : w.Fresh c)

abbrev Replies := ∀ j, (s.job j).q.Reply

abbrev root (j : Fin s.n) := Contract.root (B := history) (read := Components.entries.read)
  (.inl (s.job j)) (s.job j).listed (s.job j).top

theorem allowed (j : Fin s.n) :
    (Kind.fresh (x := w.parent.size) s.positive).allows c (s.root j).size := by
  refine ⟨s.smaller j,?_⟩
  change 8 * (s.job j).dimension ≤ 2 ^ (c * w.j.degree) * (8 * w.j.dimension)
  have h := s.small j
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 8 h

def reply (j : Fin s.n) (r : (s.root j).Answer) : (s.job j).q.Reply :=
  ⟨r.answer,r.exact.trans (Contract.root_target _ _ _),r.short⟩

def batch : Batch w.parent c where
  k := .fresh s.positive
  n := s.n
  count := s.count
  issue j := ⟨s.root j,s.allowed j⟩
  back r := s.back (fun j => s.reply j (r j))

def instruction : w.Step c := s.batch.instruction Components.entries.normal

theorem bounded : w.Bounded s.instruction :=
  fun f {_} hj => s.batch.preserves (Components.entries.contract f) Components.entries.space
    (fun j => s.compact j) hj

/-- The task issuing the whole family. -/
def task : w.Task c := ⟨s.instruction,s.bounded⟩

/-- The replies of the family computed by the contract. -/
def returned (f : Components.entries.Steps c) : s.Replies :=
  fun j => s.reply j ((Components.entries.contract f).solve (s.root j)).value

variable {α β : Type} {Γ : Context α} {Δ : Context β} {w : α → Site}
    {s : ∀ i, (w i).Fresh c}

/-- The displayed inputs of a family of fewer-letter comparisons. -/
structure Inputs (Γ : Context α) (s : ∀ i, (w i).Fresh c) : Prop where
  count : Num Γ (fun i => (s i).n)
  get : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (s (e i)).n, Num Δ (fun i => (j i).val) →
      Double.Read Δ (fun i => (s (e i)).job (j i)) ∧
      Num Δ (fun i => ((s (e i)).job (j i)).degree) ∧
      Num Δ (fun i => 2 ^ ((s (e i)).job (j i)).degree)

/-- The archived replies of a family, readable at every displayed index. -/
structure Returned (Γ : Context α) (s : ∀ i, (w i).Fresh c) (r : ∀ i, (s i).Replies) :
    Prop where
  get : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (s (e i)).n, Num Δ (fun i => (j i).val) →
      Word Δ (fun i => Solvable.reply ((s (e i)).job (j i)).u ((r (e i)) (j i)).answer)

theorem Inputs.weaken (u : Inputs Γ s) {e : β → α} (f : Inclusion Γ Δ e) :
    Inputs Δ (fun i => s (e i)) where
  count := u.count.weaken f
  get g := u.get (e := e ∘ _) ⟨g.port ∘ f.port,fun j i =>
    (g.value (f.port j) i).trans (f.value j _)⟩

variable {f : Components.entries.Steps c}

theorem send (h : Inputs Γ s) (j : ∀ i, Fin (s i).n) (hj : Num Γ (fun i => (j i).val)) :
    Adaptive.Visible (Components.entries.encoding f) Γ (fun i => (s i).root (j i)) := by
  obtain ⟨read,degree,budget⟩ := h.get (e := id) ⟨id,fun _ _ => rfl⟩ j hj
  exact Components.entries.arrive f (fun i => (s i).job (j i)) (fun i => ((s i).root (j i)).frame)
    read degree budget
    (Adaptive.TreeWire.initial (fun i => ((s i).job (j i)).charged) degree budget)
    (fun i => Components.entries.initial_list ((s i).job (j i))) (fun _ => rfl)

theorem archive (log : Adaptive.BatchRAM.Replies (Components.entries.contract f) Γ
    (x := fun i => (w i).parent) (fun i => (s i).batch)) :
    Returned Γ s (fun i => (s i).returned f) := by
  constructor
  intro β Δ e k j hj
  have r : Adaptive.BatchRAM.Replies (Components.entries.contract f) Δ
      (x := fun i => (w (e i)).parent) (fun i => (s (e i)).batch) :=
    log.pull e k.port k.value
  exact Adaptive.BatchRAM.get r j hj

/-- The physical replay of a family of fewer-letter comparisons. -/
theorem handles (h : Inputs Γ s)
    (back : ∀ {β : Type} (e : β → α) (r : ∀ i, (s (e i)).Replies),
      Returned (Γ.reindex e) (fun i => s (e i)) r →
      Word (Γ.reindex e) (fun i => (w (e i)).verdict ((s (e i)).back (r i)))) :
    Handles f Γ w (fun i => (s i).task) := by
  refine Adaptive.HandlesInstruction.batch (Components.entries.encoding f)
    (x := fun i => (w i).parent) (fun i => (s i).batch) h.count ?_ ?_
  · intro β e j hj
    exact (send (h.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩) j hj).compare
  intro β e log
  have res := back e (fun i => (s (e i)).returned f) (archive log)
  apply res.congr
  intro i
  exact (Components.entries.ordinary_verdict _ _).symm

end Fresh

end GI.RAM.Auxiliary.SingleExponential.Double.Site
