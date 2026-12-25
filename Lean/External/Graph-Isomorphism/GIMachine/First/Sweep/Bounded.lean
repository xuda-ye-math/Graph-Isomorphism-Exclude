module

public import GIMachine.Bounded
public import GIMachine.Link

@[expose] public section

/-!
# Budgeted local execution with an ordered call trace

The time argument bounds only the caller's own commands. Every call
in the ordered log is preserved, including repeated requests.
-/

namespace GI.RAM.First.Sweep

def LocalRun {Q : Type*} (P : Q → State → State → Prop)
    (code : Block) (s t : State) (log : List Q) (bound : ℕ) : Prop :=
  ∃ n, Block.Eval P code s t n log ∧ n ≤ bound

namespace LocalRun

variable {Q : Type*} {P : Q → State → State → Prop} {s t u : State}
    {a b : Block} {n m : ℕ} {l r : List Q} {p : Program} {v : Test}

theorem mono (h : LocalRun P a s t l n) (hn : n ≤ m) :
    LocalRun P a s t l m := by
  obtain ⟨_,e,hb⟩ := h
  exact ⟨_,e,Nat.le_trans hb hn⟩

theorem basic (h : RunsTo p s t n) : LocalRun P (.basic p) s t [] n := by
  obtain ⟨_,e,hb⟩ := h
  exact ⟨_,.basic e,hb⟩

theorem seq (h : LocalRun P a s t l n) (g : LocalRun P b t u r m) :
    LocalRun P (.seq a b) s u (l ++ r) (1+n+m) := by
  obtain ⟨_,e,hb⟩ := h
  obtain ⟨_,f,hc⟩ := g
  exact ⟨_,e.seq f,by omega⟩

theorem before (h : LocalRun P a s t l n) (g : RunsTo p t u m) :
    LocalRun P (.seq a (.basic p)) s u l (1+n+m) := by
  have hr := h.seq (basic g)
  rwa [List.append_nil] at hr

theorem after (g : RunsTo p s t n) (h : LocalRun P a t u l m) :
    LocalRun P (.seq (.basic p) a) s u l (1+n+m) :=
  (basic g).seq h

theorem stop (h : v.eval s = false) :
    LocalRun P (.loop v a) s s [] 1 := ⟨1,.stop h,Nat.le_refl _⟩

theorem step (h : v.eval s = true) (a₁ : LocalRun P a s t l n)
    (a₂ : LocalRun P (.loop v a) t u r m) :
    LocalRun P (.loop v a) s u (l ++ r) (1+n+m) := by
  obtain ⟨_,e,hb⟩ := a₁
  obtain ⟨_,f,hc⟩ := a₂
  exact ⟨_,.step h e f,by omega⟩

end LocalRun
end GI.RAM.First.Sweep
