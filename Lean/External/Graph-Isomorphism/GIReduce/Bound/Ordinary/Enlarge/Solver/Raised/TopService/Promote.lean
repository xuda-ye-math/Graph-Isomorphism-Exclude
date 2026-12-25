module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Top

@[expose] public section

/-!
# Moving a top computation to the original frame

Each short request in the computation has index bounded by the order of
the current top. This is a structural property of the dialogue, including
continuations after incorrect answers. It lets the interpreter keep every
request unchanged without testing orders or looking up any group data.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.TopService

open GI.Bound

variable {d e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {c q : Rules} {α β : Type}

/-- The exponent for the index is independent of the local base degree. -/
def budget (q : Rules) (p : Monomial) (e : ℕ) : Rules where
  prices := (q.atRoot p).prices
  ambient := Raised.ambient p q.ambient e
  base := (q.atRoot p).base
  index := e

def Confined : F.ShortProgram q α → Prop
  | .done _ => True
  | .charge _ t => Confined t
  | .ask z k => z.val.J.logIndex ≤ F.topLog ∧ ∀ y, Confined (k y)

theorem Confined.bind {t : F.ShortProgram q α} {k : α → F.ShortProgram q β}
    (ht : Confined t) (hk : ∀ x, Confined (k x)) : Confined (t.bind k) := by
  induction t with
  | done x => exact hk x
  | charge _ _ ih => exact ih ht
  | ask _ _ ih => exact ⟨ht.1, fun y => ih y (ht.2 y)⟩

theorem Confined.substitute {Q : Type} {Reply : Q → Type} (t : Query Reply α)
    {k : ∀ x, F.ShortProgram q (Reply x)} (hk : ∀ x, Confined (k x)) :
    Confined (t.substitute k) := by
  induction t with
  | done => trivial
  | charge _ _ ih => exact ih
  | ask z _ ih => exact (hk z).bind ih

variable (h : R.Raised F p e) (hc : RulesWithin j (budget q p e) c)

include h hc in
theorem allowed (z : F.Request q) (hz : z.val.J.logIndex ≤ F.topLog) :
    R.Allowed c z.val := by
  apply hc.allowed
  refine ⟨?_, z.property.top.trans (h.transfer q.ambient), ?_, ?_⟩
  · change _ ≤ (q.prices.bits.substitute p).eval _ _
    rw [Monomial.substitute_eval]
    exact z.property.bits.trans (q.prices.bits.mono_size _ h.measure)
  · exact z.property.degree.trans (Nat.mul_le_mul (Nat.succ_le_succ h.localOrder)
      (Rules.root_log h.measure _))
  exact fun hr => hz.trans (h.initial hr)

/-- Reuse the actual question, adding only its proof at the root. -/
def send (z : F.Request q) (hz : z.val.J.logIndex ≤ F.topLog) : R.Request c :=
  ⟨z.val, allowed h hc z hz⟩

def promote : (t : F.ShortProgram q α) → Confined t → R.ShortProgram c α
  | .done x, _ => .done x
  | .charge n t, ht => .charge n (promote t ht)
  | .ask z k, ht => .ask (send h hc z ht.1) fun y => promote (k y) (ht.2 y)

variable (f : R.ShortAnswers c)

include h hc f in
/-- A local reply function used only to prove the simulation. Replies on
unreachable questions do not affect the promoted program. -/
theorem answers :
    ∃ g : F.ShortAnswers q, ∀ z hz, g z = f (send h hc z hz) := by
  classical
  refine ⟨fun z => if hz : z.val.J.logIndex ≤ F.topLog then f (send h hc z hz) else none, ?_⟩
  intro z hz
  exact dite_eq_left hz

theorem simulate (t : F.ShortProgram q α) (ht : Confined t) :
    ∃ g : F.ShortAnswers q,
      (promote h hc t ht).run f = t.run g ∧
      (promote h hc t ht).localCost f = t.localCost g ∧
      ((promote h hc t ht).requests f).length = (t.requests g).length ∧
      (ValidShort f (promote h hc t ht) → ValidShort g t) := by
  obtain ⟨g, hg⟩ := answers h hc f
  refine ⟨g, ?_⟩
  induction t with
  | done => exact ⟨rfl, rfl, rfl, fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | charge n t ih =>
    obtain ⟨hr, hw, hl, hv⟩ := ih ht
    exact ⟨hr, congrArg (n + ·) hw, hl, hv⟩
  | ask z k ih =>
    let w := send h hc z ht.1
    obtain ⟨hr, hw, hl, hv⟩ := ih (f w) (ht.2 (f w))
    simp only [promote, Query.run, Query.localCost, Query.requests,
      ValidShort, List.length_cons, hg z ht.1]
    refine ⟨hr, hw, congrArg Nat.succ hl, ?_⟩
    intro hf y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hg _ ht.1]
      exact hf w List.mem_cons_self
    exact hv (fun a ha => hf a (List.mem_cons_of_mem _ ha)) y hy

end GI.Faithful.Ordinary.Frame.Raised.TopService
