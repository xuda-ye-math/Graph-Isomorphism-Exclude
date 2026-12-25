module

public import GIMachine.Graph.Rooted.Formula.Basic

@[expose] public section

/-!
# Compiling temporary expressions

The size passed to a continuation is enlarged by the budget for computing
its temporary. A single instruction can increase a given register length
by at most one, so this enlarged size covers every computed word.
-/

namespace GI.RAM.Formula

variable {α : Type} {Γ : Context α} {f g w : α → Bits}
variable {s : State} {x : α} {t : ℕ} {L : Layout Γ}

def Layout.tmp (L : Layout Γ) : Layout Γ :=
  ⟨L.reg, L.base, L.base+1, fun i => (L.below i).trans (Nat.lt_succ_self _),
    Nat.lt_succ_self _, fun i => (L.below i).ne⟩

def Layout.next (L : Layout Γ) : Layout Γ :=
  ⟨L.reg, L.dst, L.base+1, fun i => (L.below i).trans (Nat.lt_succ_self _),
    L.output.trans (Nat.lt_succ_self _), L.apart⟩

theorem Ready.mono (h : Ready L s x t) {u : ℕ} (htu : t ≤ u) : Ready L s x u :=
  ⟨h.read, fun i => (h.bound i).trans htu, h.free⟩

theorem Ready.tmp (h : Ready L s x t) : Ready L.tmp s x t :=
  ⟨h.read, h.bound, fun j hj => h.free j (Nat.le_of_lt hj)⟩

theorem Ready.next (h : Ready L s x t) (v : Bits) : Ready L.next (s.set L.base v) x t :=
  ⟨fun i => (s.set_other (L.below i).ne _).trans (h.read i), h.bound,
    fun j hj => (s.set_other (Nat.ne_of_gt hj) _).trans (h.free j (Nat.le_of_lt hj))⟩

theorem Ready.dst (h : Ready L s x t) (v : Bits) : Ready L (s.set L.dst v) x t :=
  ⟨fun i => (s.set_other (L.apart i) _).trans (h.read i), h.bound,
    fun j hj => (s.set_other (L.output.trans_le hj).ne' _).trans (h.free j hj)⟩

theorem Word.temp (h : Word Γ f) (L : Layout Γ) :
    ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧
      ∀ (s : State) (x : α) (t : ℕ), Ready L s x t →
        RunsTo p s (s.set L.base (f x)) (b t) ∧ (f x).length ≤ b t := by
  obtain ⟨p, b, hb, run⟩ := h L.tmp
  refine ⟨p, b, hb, fun s x t a => ?_⟩
  have r := run s x t a.tmp
  change RunsTo p s (s.set L.base (f x ++ s.reg L.base)) (b t) at r
  rw [a.free _ le_rfl, List.append_nil] at r
  have hlen := Driver.register_length r L.base
  rw [State.set_here, a.free _ le_rfl, List.length_nil, Nat.zero_add] at hlen
  exact ⟨r, hlen⟩

/-- The continuation consumes the temporary and restores the original state
except for its result. It may reuse the entire scratch region. -/
theorem Word.stage (h : Word Γ f)
    (finish : ∀ L : Layout Γ, ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧
      ∀ (s : State) (x : α) (t : ℕ), Ready L s x t → (f x).length ≤ t →
        RunsTo p (s.set L.base (f x)) (s.set L.dst (w x ++ s.reg L.dst)) (b t)) :
    Word Γ w := by
  intro L
  obtain ⟨p, b, hb, run⟩ := h.temp L
  obtain ⟨q, c, hc, done⟩ := finish L
  refine ⟨.seq p q, _, ((Poly.const 1).add hb).add (hc.comp (Poly.input.add hb)), ?_⟩
  intro s x t a
  obtain ⟨r, le⟩ := run s x t a
  exact r.seq (done s x (t+b t) (a.mono (by omega)) (by omega))

theorem Word.stage₂ (hf : Word Γ f) (hg : Word Γ g)
    (finish : ∀ L : Layout Γ, ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧
      ∀ (s : State) (x : α) (t : ℕ), Ready L s x t → (f x).length ≤ t → (g x).length ≤ t →
        RunsTo p ((s.set L.base (f x)).set (L.base+1) (g x))
          (s.set L.dst (w x ++ s.reg L.dst)) (b t)) :
    Word Γ w := by
  apply hf.stage
  intro L
  obtain ⟨p, b, hb, run⟩ := hg.temp L.next
  obtain ⟨q, c, hc, done⟩ := finish L
  refine ⟨.seq p q, _, ((Poly.const 1).add hb).add (hc.comp (Poly.input.add hb)), ?_⟩
  intro s x t a le
  obtain ⟨r, lt⟩ := run _ x t (a.next (f x))
  exact r.seq (done s x (t+b t) (a.mono (by omega)) (by omega) (by omega))

/-- Evaluate a word once for a subformula that can read it repeatedly. -/
theorem Word.letWord (hf : Word Γ f) (hg : Word (Γ.adjoin f) g) : Word Γ g := by
  apply hf.stage
  intro L
  let M : Layout (Γ.adjoin f) := {
    reg := fun i => match i with | none => L.base | some j => L.reg j
    dst := L.dst
    base := L.base+1
    below := by
      rintro (_ | i)
      · exact Nat.lt_succ_self _
      · exact (L.below i).trans (Nat.lt_succ_self _)
    output := L.output.trans (Nat.lt_succ_self _)
    apart := by
      rintro (_ | i)
      · exact L.output.ne'
      · exact L.apart i }
  obtain ⟨p, b, hb, run⟩ := hg M
  refine ⟨.seq p (clear L.base), _, ((Poly.const 1).add hb).add
    (((Poly.const 2).mul Poly.input).add (Poly.const 1)), ?_⟩
  intro s x t a le
  have ready : Ready M (s.set L.base (f x)) x t := by
    refine ⟨?_, ?_, (a.next (f x)).free⟩
    · rintro (_ | i)
      · exact State.set_here ..
      · exact (a.next (f x)).read i
    · rintro (_ | i)
      · exact le
      · exact a.bound i
  have r := run _ x t ready
  change RunsTo p _ ((s.set L.base (f x)).set L.dst
    (g x ++ (s.set L.base (f x)).reg L.dst)) (b t) at r
  rw [State.set_other _ L.output.ne, State.swap_set _ L.output.ne'] at r
  have d := clear_exec _ L.base (f x)
    (State.set_here (s.set L.dst (g x ++ s.reg L.dst)) _ _)
  rw [State.set_set, State.set_eq _ ((a.dst _).free _ le_rfl)] at d
  exact (r.seq d.within).mono (by omega)

end GI.RAM.Formula
