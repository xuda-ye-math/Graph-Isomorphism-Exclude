module

public import GIE.Selection.Program

@[expose] public section

/-! # The exclusion and tuple rules share one boundary-table algorithm -/

noncomputable section
namespace GIE.Cores

open GI GIE.Pieces GIE.Boundary GIE.Closure Equiv

variable {n b t k : ℕ} {A B : Piece n} {p : Maps n}

/-- Zero denotes the original exclusion rule. Positive lengths use
exactly the class and the single expansion of Appendix A. -/
def route (A : Piece n) (b t k : ℕ) : Cut n where
  piece := A
  core := if k = 0 then (core A b t).core else (Selection.core A t k).core
  seed := by split; exact (core A b t).seed; exact (Selection.core A t k).seed
  sub := by split; exact (core A b t).sub; exact (Selection.core A t k).sub

theorem route_zero : route A b t 0 = core A b t := rfl

theorem route_positive (h : k ≠ 0) : route A b t k = Selection.core A t k := by
  unfold route
  simp only [ite_eq_right h]
  rfl

theorem route_map (h : A.Iso B p) (b t k : ℕ) :
    (route A b t k).Transport (route B b t k) p := by
  by_cases u : k = 0
  · subst k
    exact core_map h b t
  · rw [route_positive u,route_positive u]
    exact Selection.core_map h t k

open GIE.Records
namespace Request

def trials (u : Selection.Request) :=
  if u.k = 0 then u.toTest.width else u.width

theorem trial_count (u : Selection.Request) (h : u.k ≠ 0) :
    trials u = (u.n+1)^u.k ∧ trials u ≤ (u.n+2)^u.k := by
  rw [trials,ite_eq_right h]
  exact ⟨rfl,Nat.pow_le_pow_left (Nat.le_succ _) _⟩

def single (u : Selection.Request) (h : u.k = 0) (j : Fin (trials u)) :
    Fin u.toTest.width := ⟨j.val,by simpa only [trials,ite_eq_left h] using j.isLt⟩

def multi (u : Selection.Request) (h : u.k ≠ 0) (j : Fin (trials u)) :
    Fin u.width := ⟨j.val,by simpa only [trials,ite_eq_right h] using j.isLt⟩

def pools (u : Selection.Request) (R : CoprimeSolver) (j : Fin (trials u)) :
    Candidate.Pool u.n u.t :=
  if h : u.k = 0 then u.toTest.pools R (single u h j) else u.pools R (multi u h j)

theorem cover (u : Selection.Request) (R : CoprimeSolver) (hn : 0 < u.n)
    (hb : amount u.B.mark ≤ u.b) {p : Maps u.n} (h : u.A.Iso u.B p) :
    ∃ j, ∃ q ∈ Candidate.members (pools u R j),
      ∀ x, (route u.B u.b u.t u.k).core x → q x = p x := by
  by_cases e : u.k = 0
  · obtain ⟨j,q,z,w⟩ := u.toTest.covers R hn hb h
    refine ⟨⟨j.val,by simpa only [trials,ite_eq_left e] using j.isLt⟩,q,?_,?_⟩
    · rw [pools,dite_eq_left e]; exact z
    · rw [e,route_zero]; exact w
  · obtain ⟨j,q,z,w⟩ := u.covers R hb h
    refine ⟨⟨j.val,by simpa only [trials,ite_eq_right e] using j.isLt⟩,q,?_,?_⟩
    · rw [pools,dite_eq_right e]; exact z
    · rw [route_positive e]; exact w

end Request

end GIE.Cores
