module

public import GIReduce.Abelian.Types.Compare
public import GIReduce.Abelian.Types.Submit

@[expose] public section

/-!
# Finishing the principal comparison grid

With a single label the only entry is the full transporter. Otherwise
run the projected table, ask for one kernel stabilizer and then issue
the optional normalized preliminary request.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C) (W : Grid N s)

omit [DecidableEq P] in
theorem unique_label (hz : ¬ 2 ≤ (roster N s hs hn).length) (a : Labels N s) :
    a = anchor N s hs hn := by
  apply (number N s hs hn).injective
  rw [anchor,Equiv.apply_symm_apply]
  apply Fin.ext
  have := (number N s hs hn a).isLt
  change (number N s hs hn a).val = 0
  omega

omit [DecidableEq P] in
theorem solo_exact (hW : Projection.Recovery.Exact N.action W x y)
    (hz : ¬ 2 ≤ (roster N s hs hn).length) :
    answers (W (anchor N s hs hn) (anchor N s hs hn)) = {g | N.action.act g x = y} := by
  rw [answers,hW,← table_matches N.action (listGroup s) x y]
  ext g
  constructor
  · intro hg a
    rw [unique_label N s hs hn hz a,unique_label N s hs hn hz
      ((labelsAction N s).act (anchor N s hs hn) g)]
    exact hg
  · intro hg
    have hm := hg (anchor N s hs hn)
    rw [unique_label N s hs hn hz ((labelsAction N s).act (anchor N s hs hn) g)] at hm
    exact hm

def after : Program N s D C (Tables.Answer N.G) :=
  let a := anchor N s hs hn
  if 2 ≤ (roster N s hs hn).length then
    match checkedTop N s hs hn W D R with
    | none => .done none
    | some I => .ask (.table I) fun t =>
      .ask (.probe a) fun b => finalStage N s hs hn D C R W t b
  else .done (W a a)

theorem after_exact (hW : Projection.Recovery.Exact N.action W x y)
    (h : Valid N s hs hn D C f (after N s hs hn D C R W)) :
    answers ((after N s hs hn D C R W).run f) = {g | N.action.act g x = y} := by
  by_cases hz : 2 ≤ (roster N s hs hn).length
  · obtain ⟨I,hI,he⟩ := checked_exact N s hs hn x y W D R hW
    simp only [Valid,after,ite_eq_left hz,hI,Query.requests,Query.run] at h ⊢
    have ht : answers (f (.table I)) = I.solutions := h _ List.mem_cons_self
    exact final_exact N s hs hn D C R x y f W _ _ hW (ht.trans he)
      (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ hu => h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
  · simp only [after,ite_eq_right hz,Query.run]
    exact solo_exact N s hs hn x y W hW hz

def finishGrid : Option (Grid N s) → Program N s D C (Tables.Answer N.G)
  | none => .done none
  | some M => after N s hs hn D C R M

def execute : Program N s D C (Tables.Answer N.G) :=
  (collect N s hs hn D C x y).bind (finishGrid N s hs hn D C R)

theorem grid_correct (o : Option (Grid N s))
    (ho : Collected N s x y o)
    (h : Valid N s hs hn D C f (finishGrid N s hs hn D C R o)) :
    answers ((finishGrid N s hs hn D C R o).run f) = {g | N.action.act g x = y} := by
  cases o with
  | none => exact Eq.symm ho
  | some M => exact after_exact N s hs hn D C R x y f M ho h

theorem execute_exact (h : Valid N s hs hn D C f (execute N s hs hn D C R x y)) :
    answers ((execute N s hs hn D C R x y).run f) = {g | N.action.act g x = y} := by
  rw [Valid,execute,Query.requests_bind] at h
  have he := collect_exact N s hs hn D C x y f (fun _ hi => h _ (List.mem_append_left _ hi))
  rw [execute,Query.run_bind]
  exact grid_correct N s hs hn D C R x y f ((collect N s hs hn D C x y).run f) he
    (fun _ hi => h _ (List.mem_append_right _ hi))

end GI.Vector.Affine.Frame.Types
