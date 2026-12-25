module

public import GIReduce.Abelian.Types.Ordinary.Series
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Vector

@[expose] public section

/-!
# Weight of one homogeneous split

A local table has no recursive weight. An attachment must
produce preliminary children only. All other fragments are
charged at the maximum vector weight.
-/

noncomputable section

namespace GI.Tasks.Branch.Series

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {I α : Type} {Reply : I → Type}
    (S : Series go Reply) (f : R.ShortAnswers C)

def weight (z : I) :=
  (((S.part z).visits f).map (fun y => B.weight (B.next x y))).sum

theorem weight_bound (z : I) (h : S.guard z) :
    S.weight f z ≤ 4 * (S.mass z:ℝ)^4 := by
  have he := sum_scaled (a := 1) (b := 4) (g := fun q => B.weight (B.next x q))
    (h := fun q => B.mass (B.next x q)^4) ((S.part z).visits f)
    (fun q => by rw [one_mul]; exact (B.weight_bounds _).2)
  rw [one_mul] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa using (S.part z).fourth f h

theorem preliminary_bound (z : I) (h : S.guard z)
    (ht : ∀ y ∈ (S.part z).visits f, (B.label (B.next x y)).kind = .preliminary) :
    S.weight f z ≤ (S.mass z:ℝ)^4 := by
  have he : ((S.part z).visits f).map (fun y => B.weight (B.next x y)) =
      ((S.part z).visits f).map (fun y => B.mass (B.next x y)^4) := by
    apply List.map_congr_left
    intro y hy
    simp [Branch.weight,ht y hy]
  rw [weight,he]
  simpa using (S.part z).fourth f h

theorem total_weight (l : List I) :
    ((l.flatMap fun z => (S.part z).visits f).map
      (fun y => B.weight (B.next x y))).sum = (l.map (S.weight f)).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    rfl

end GI.Tasks.Branch.Series
