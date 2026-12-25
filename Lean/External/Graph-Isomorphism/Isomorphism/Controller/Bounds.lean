module

public import Isomorphism.Controller.Geometry
public import GIMachine.Graph.Controller.Eligibility

@[expose] public section

/-!
# Composing the local budgets in a graph traversal

A certificate records an actual execution, an upper bound on local
steps, a bound on the number of calls and the reference width test
for every call. It does not prescribe any particular witnesses.
-/

namespace GI.Graph.Greedy

open RAM

variable {n d : ℕ}

def ExecutesAt (G H : SimpleGraph (Fin n)) (port : Request d → State → State → Prop)
    (p : Block) (s t : State) (fee calls : ℕ) : Prop :=
  ∃ work qs, Block.Eval port p s t work qs ∧ work ≤ fee ∧ qs.length ≤ calls ∧
    ∀ q ∈ qs, WithinComparison G H q

namespace ExecutesAt

variable {G H : SimpleGraph (Fin n)} {port : Request d → State → State → Prop}
  {p q : Block} {s t z : State} {u v x y : ℕ} {test : Test} {program : Program}

theorem mono (h : ExecutesAt G H port p s t u x) (hf : u ≤ v) (hc : x ≤ y) :
    ExecutesAt G H port p s t v y := by
  obtain ⟨w,l,e,a,b,c⟩ := h
  exact ⟨w,l,e,a.trans hf,b.trans hc,c⟩

theorem basic (h : RunsTo program s t u) :
    ExecutesAt G H port (.basic program) s t u 0 := by
  obtain ⟨w,e,a⟩ := h
  exact ⟨w,[],.basic e,a,le_rfl,by simp⟩

theorem seq (l : ExecutesAt G H port p s t u x) (r : ExecutesAt G H port q t z v y) :
    ExecutesAt G H port (.seq p q) s z (1+u+v) (x+y) := by
  obtain ⟨_,_,el,al,bl,cl⟩ := l
  obtain ⟨_,_,er,ar,br,cr⟩ := r
  refine ⟨_,_,.seq el er,by omega,by rw [List.length_append]; omega,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (cl a) (cr a)

theorem branch {b : Bool} (ht : test.eval s = b)
    (h : ExecutesAt G H port (if b then p else q) s t u x) :
    ExecutesAt G H port (.branch test p q) s t (1+u) x := by
  obtain ⟨w,l,e,a,f,c⟩ := h
  exact ⟨1+w,l,.branch (by rw [ht]; exact e),by omega,f,c⟩

theorem stop (h : test.eval s = false) :
    ExecutesAt G H port (.loop test p) s s 1 0 :=
  ⟨1,[],.stop h,le_rfl,le_rfl,by simp⟩

theorem step (ht : test.eval s = true)
    (l : ExecutesAt G H port p s t u x) (r : ExecutesAt G H port (.loop test p) t z v y) :
    ExecutesAt G H port (.loop test p) s z (1+u+v) (x+y) := by
  obtain ⟨_,_,el,al,bl,cl⟩ := l
  obtain ⟨_,_,er,ar,br,cr⟩ := r
  refine ⟨_,_,.step ht el er,by omega,by rw [List.length_append]; omega,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (cl a) (cr a)

end ExecutesAt

/-- A gate around code with calls. The chosen branch runs with the original frame. -/
def guarded (g : Gate) (p : Block) : Block :=
  .seq (.basic (g.bit 0))
    (.branch (.top 0) (.seq (.basic (.op (.pop 0))) p) (.basic (.op (.pop 0))))

theorem guarded_run {G H : SimpleGraph (Fin n)} {port : Request d → State → State → Prop}
    {p : Block} {s t : State} {fee u x : ℕ} {b : Bool} {g : Gate}
    (h₀ : s.reg 0 = []) (h : Gate.Holds g s b fee)
    (yes : b = true → ExecutesAt G H port p s t u x) (no : b = false → s = t) :
    ExecutesAt G H port (guarded g p) s t (fee + u + 5) x := by
  have e := h.bit 0
  rw [h₀] at e
  have pop : Executes (.op (.pop 0)) (s.set 0 [b]) s 1 := by
    simpa [Op.apply,Op.cost,s.set_eq h₀] using Executes.op (s.set 0 [b]) (.pop 0)
  have test : (Test.top 0).eval (s.set 0 [b]) = b := by simp [Test.eval]
  apply ExecutesAt.mono (u := 1+(fee+1)+(1+(1+1+u))) (x := 0+x) _ (by omega) (by omega)
  apply (ExecutesAt.basic e).seq
  apply ExecutesAt.branch test
  cases b with
  | false =>
    rw [← no rfl]
    exact (ExecutesAt.basic pop.within).mono (by omega) (Nat.zero_le _)
  | true =>
    exact ((ExecutesAt.basic pop.within).seq (yes rfl)).mono le_rfl (by omega)

end GI.Graph.Greedy
