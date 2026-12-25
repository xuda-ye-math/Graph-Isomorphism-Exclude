module

public import GIReduce.Bound.Window.Width

@[expose] public section

/-!
# Polynomial lengths for the closed machine

The input estimate includes an arbitrary supplied list of generators.
The output estimate only needs the solver's independent quadratic
generator bound, even for an empty or a one-point domain.
-/

namespace GI.Faithful.Window.Closed

open GraphIso GraphIso.Cost GraphIso.TM

variable (q : Task)

theorem encode_items :
    (encode q).length ≤
      (q.n*3+1 + (q.n*3+1)) +
        (q.n*(q.n+1)+1 + (q.n*2+1) +
          (permSize q.n + (q.n+1 + (q.gens.length*(permSize q.n + 1) + 1)))) := by
  change ((ser Ty.str (Bridge.colours q) ++ ser Ty.str (Bridge.colours q)) ++
    (ser Ty.win (Bridge.mask q.n) ++ (ser Ty.perm (PermData.ofPerm q.shift) ++
      (ser .nat q.n ++ ser Ty.gens (Bridge.generators q))))).length ≤ _
  simp only [List.length_append]
  have hg := gens_size (Bridge.generators_valid q)
  rw [show (Bridge.generators q).length = q.gens.length from List.length_map _] at hg
  exact Nat.add_le_add (Nat.add_le_add (colour_size q) (colour_size q))
    (Nat.add_le_add (mask_size _)
      (Nat.add_le_add (perm_size (PermData.valid_ofPerm _)) (Nat.add_le_add (nat_size _) hg)))

theorem encode_length : (encode q).length ≤ 16 * (q.n + 1)^2 * (q.gens.length+1) := by
  apply (encode_items q).trans
  unfold permSize
  nlinarith [Nat.zero_le (q.n^2*q.gens.length), Nat.zero_le (q.n*q.gens.length)]

theorem format_items (y : AnswerData Ty.unit) (hy : Bridge.Proper q y)
    (hs : Bridge.Short q y) :
    (ser outputType y).length ≤
      permSize q.n + (q.n+1 + (2*q.n*(2*q.n)*(permSize q.n + 1) + 1)) + 1 := by
  cases y with
  | none => exact Nat.le_add_left 1 _
  | some a =>
    have hg := hs a rfl
    rw [Bridge.Proper,AnsOK] at hy
    change (Sym.tag Tag.some :: (ser Ty.perm a.1 ++ (ser .nat a.2.degree ++
      (ser Ty.gens a.2.gens ++ [])))).length ≤ _
    simp only [List.length_cons,List.length_append,List.length_nil,Nat.add_zero]
    rw [hy.2.1]
    exact Nat.add_le_add_right (Nat.add_le_add (perm_size hy.1)
      (Nat.add_le_add (nat_size _) ((gens_size hy.2.2.1.1).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hg) 1)))) 1

theorem answer_length : (answer q).length ≤ 16 * (q.n+1)^4 := by
  apply (format_items q (output q) (proper q).1 (proper q).2).trans
  unfold permSize
  nlinarith [Nat.zero_le (q.n^3),Nat.zero_le (q.n^4)]

theorem certificate : ∃ c, ∀ x : Task, ∃ tr : Trace Signature.empty,
    Runs Ctx.empty.O (solver.proc Ty.denote) (entry Ty.denote (input x)) (output x) tr ∧
    tr.localCost ≤ x.bound c ∧
    x.Valid (Bridge.decode x (output x)) ∧
    (encode x).length ≤ 16 * (x.n + 1)^2 * (x.gens.length+1) ∧
    (answer x).length ≤ 16 * (x.n+1)^4 := by
  obtain ⟨c,hc⟩ := Bridge.priced
  refine ⟨c,fun x => ?_⟩
  obtain ⟨tr,hr,hp⟩ := execution x
  exact ⟨tr,hr,hp.trans (hc x),correct x,encode_length x,answer_length x⟩

end GI.Faithful.Window.Closed
