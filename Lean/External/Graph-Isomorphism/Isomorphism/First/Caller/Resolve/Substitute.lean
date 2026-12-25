module

public import GIMachine.Link

@[expose] public section

/-!
# Replacing a block call by a second block

This operation preserves the order of calls. A local charge for each
replaced call is added to the original overhead. Repeated occurrences
are counted separately.
-/

namespace GI.RAM.Block

def substitute : Block → Block → Block
  | .basic p, _ => .basic p
  | .call, sub => sub
  | .seq p q, sub => .seq (substitute p sub) (substitute q sub)
  | .branch b p q, sub => .branch b (substitute p sub) (substitute q sub)
  | .loop b p, sub => .loop b (substitute p sub)

theorem link_substitute (sub p : Block) (q : Program) :
    (p.substitute sub).link q = p.link (sub.link q) := by
  induction p <;> simp [substitute,link, *]

variable {X Y : Type*} {P : X → State → State → Prop} {R : Y → State → State → Prop}
  {p sub : Block} {s t : State} {n : ℕ} {log : List X}
  {f : X → Y} {fee : X → ℕ}

def Replaces (sub : Block) (P : X → State → State → Prop) (R : Y → State → State → Prop)
    (f : X → Y) (fee : X → ℕ) : Prop :=
  ∀ x s t, P x s t → ∃ n, Eval R sub s t n [f x] ∧ n ≤ fee x

theorem Eval.substitute (h : Eval P p s t n log) (hs : Replaces sub P R f fee) :
    ∃ m, Eval R (p.substitute sub) s t m (log.map f) ∧
      m ≤ n + (log.map fee).sum := by
  induction h with
  | basic h => exact ⟨_, .basic h, by simp⟩
  | call h =>
    obtain ⟨m,hr,hb⟩ := hs _ _ _ h
    exact ⟨m,hr,by simpa using hb⟩
  | seq _ _ ih jh =>
    obtain ⟨i,hi,bi⟩ := ih
    obtain ⟨j,hj,bj⟩ := jh
    rw [List.map_append,List.map_append,List.sum_append]
    exact ⟨_,hi.seq hj,by omega⟩
  | @branch b a c s t n l _ ih =>
    obtain ⟨i,hi,bi⟩ := ih
    refine ⟨1+i,Eval.branch ?_,by omega⟩
    split at hi <;> rename_i h <;> simpa only [h,Bool.false_eq_true,↓reduceIte] using hi
  | stop h => exact ⟨_, .stop h,by simp⟩
  | step h _ _ ih jh =>
    obtain ⟨i,hi,bi⟩ := ih
    obtain ⟨j,hj,bj⟩ := jh
    rw [List.map_append,List.map_append,List.sum_append]
    exact ⟨_,Eval.step h hi hj,by omega⟩

end GI.RAM.Block
