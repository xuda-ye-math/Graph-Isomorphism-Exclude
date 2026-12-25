module

public import GIReduce.Algebra.Finite.Cost.Bounds.Rates

@[expose] public section

/-!
# Linking local data bounds to the transport call tree

Each positive recursive answer is compressed before its generator list
can be used by another call. A split receives the resulting shortness
proof and must provide the data invariant to every child it actually
calls. The height index reserves generator space for future levels.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {D extra a b h k H : ℕ} {c : Capacity P}

def Short (P : Type w) {G : Type*} [Group G] {S : Set G} (r : Result S extra a) : Prop :=
  SmallAnswer P r.answer

structure Ticket (T : Rates.{u,v} p c) {G : Type*} [Group G] {S : Set G}
    (r : Result S extra a) (h : ℕ) where
  report : Report T.total r.work h
  short : Short P r

def Ticket.relax {T : Rates.{u,v} p c} {G : Type*} [Group G] {S : Set G} {r : Result S extra a}
    (t : Ticket T r h) (hb : a ≤ b) (hk : h ≤ k) : Ticket T (r.relax hb) k :=
  ⟨t.report.relax hk,t.short⟩

structure Schedule (E : Engine.{u,v} p P D extra) (T : Rates.{u,v} p c) (H : ℕ) where
  valid : ∀ N, E.Job N → Prop
  shift : ∀ N x s w, valid N x → valid (N.restrict s) (E.branch N x s w)
  zero : ∀ N x h, (E.zero N x h).work = 1
  scalar : ∀ N x h, (E.scalar N x h).work = 1
  fees : ∀ N x, N.action.Scalar → valid N x → ∀ h, Fits c N h → Fee T.body
  split : ∀ N x (hd : N.dimension ≤ D) (C : N.Cut) a b
    (low : ∀ R : C.lower.Section, ∀ y, Result (E.hits R.frame y) extra a)
    (high : ∀ R : C.upper.Section, ∀ y, Result (E.hits R.frame y) extra b)
    (h : ℕ), H ≤ h → Fits c N (h+1) → valid N x → C.rows.length ≤ N.width →
    Fee T.phase →
    (∀ R y, Fits c R.frame h → valid R.frame y → Ticket T (low R y) h) →
    (∀ R y, Fits c R.frame h → valid R.frame y → Ticket T (high R y) h) →
    Report T.total (E.split N x hd C a b low high).work (h+1)

variable [DecidableEq P] {E : Engine.{u,v} p P D extra}

theorem shortened {N : Frame.{u,v} p P} {x : E.Job N}
    (r : Result (E.hits N x) extra a) : Short P (E.shorten N r) :=
  fun _ => r.short N.π N.points N.faithful N.full

omit [Fintype P] [DecidableEq P] in
theorem shifted_short {G H : Type*} [Group G] [Group H] (f : H →* G) (u : G)
    {r : Option (GeneratorCoset H)} (hr : SmallAnswer P r) :
    SmallAnswer P (Result.shift f u r) := by
  intro z hz
  unfold Result.shift at hz
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hz
  exact (List.length_map ..).le.trans (hr v hv)

def Ticket.restore {T : Rates.{u,v} p c} {G : Type*} [Group G] {A B : Set G}
    {r : Result A extra a} (t : Ticket T r h) (he : A = B) (hk : h ≤ k) :
    Ticket T (r.replace he) k := ⟨t.report.relax hk,t.short⟩

open Position.Batches in
def branchReport {T : Rates.{u,v} p c} (N : Frame.{u,v} p P) (e : Fits c N (h+1))
    {cap : ℕ} {S : Set N.G} (s : List N.G) (hi : (listGroup s).index ≤ cap)
    (hk : cap ≤ branchCap c.b) (hc : TernaryClosed S)
    (solve : ∀ w : N.G, Result {g : listGroup s | g.val * w ∈ S} extra a)
    (t : ∀ w, Ticket T (solve w) h) (fee : Fee T.phase) :
    Report T.total (N.branch s hi hc solve).work (h+1) :=
  let ws := transversals N.gens cap N.π N.points N.faithful N.full s
  have hw := transversals_spec N.gens cap N.π N.points N.faithful N.full s N.generated hi
  let charge := T.gather e s ws (hw.1.trans hk) (fun w => (solve w).answer) (fun w => (t w).short)
  (branches N s hi hc solve (fun w => (t w).report)).visit (plus fee charge)

end GI.FiniteAlgebra.Dispatch.Cost
