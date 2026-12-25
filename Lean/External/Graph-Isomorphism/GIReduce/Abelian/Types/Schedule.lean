module

public import GIReduce.Abelian.Types.After

@[expose] public section

/-!
# Counting the complete principal trace

The vector budget counts the kernel probe. It remains z squared
for every run, including runs with incorrect replies. The top
and preliminary services are each used at most once.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

namespace Ticket

variable {N s D C}

def vector : Ticket N s D C → Bool
  | .compare _ _ _ | .probe _ => true
  | _ => false

def top : Ticket N s D C → Bool
  | .table _ => true
  | _ => false

def new : Ticket N s D C → Bool
  | .preliminary _ => true
  | _ => false

structure Budget (l : List (Ticket N s D C)) (m : ℕ) : Prop where
  homogeneous : l.countP vector ≤ m
  available : l.countP top ≤ 1
  preliminary : l.countP new ≤ 1

theorem empty (m : ℕ) : Budget (N := N) (s := s) (D := D) (C := C) [] m :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem suffix (I : Tables.Input Q) (a : Labels N s) (l : List (Request C.map.range))
    (hl : l.length ≤ 1) :
    Budget (.table I :: .probe a :: l.map (preliminary (D := D) (C := C))) 1 := by
  constructor <;> simp only [List.countP_cons,List.countP_map,Function.comp_def,
    vector,top,new,List.countP_true,List.countP_false,Function.const_apply,
    Bool.false_eq_true,not_false_eq_true,ite_eq_left,ite_eq_right,zero_add,add_zero]
  all_goals first | exact Nat.le_refl _ | exact hl

theorem prepend (l : List (Ticket N s D C)) (k : ℕ) (h : Budget l k)
    (u : List (Ticket N s D C)) (hu : ∀ i ∈ u, vector i = true)
    (n : ℕ) (hn : u.length + k ≤ n) : Budget (u ++ l) n := by
  have ht : u.countP top = 0 := List.countP_eq_zero.mpr fun i hi => by
    have hh := hu i hi
    cases i <;> simp_all only [top,vector,Bool.false_eq_true,not_false_eq_true]
  have hr : u.countP new = 0 := List.countP_eq_zero.mpr fun i hi => by
    have hh := hu i hi
    cases i <;> simp_all only [new,vector,Bool.false_eq_true,not_false_eq_true]
  constructor
  · rw [List.countP_append]
    exact (Nat.add_le_add List.countP_le_length h.homogeneous).trans hn
  · rw [List.countP_append,ht,zero_add]; exact h.available
  · rw [List.countP_append,hr,zero_add]; exact h.preliminary

end Ticket

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C)

def spare := if 2 ≤ (roster N s hs hn).length then 1 else 0

theorem after_budget (W : Grid N s) :
    Ticket.Budget ((after N s hs hn D C R W).requests f) (spare N s hs hn) := by
  by_cases hz : 2 ≤ (roster N s hs hn).length
  · simp only [after,spare,ite_eq_left hz]
    split
    · exact Ticket.empty _
    next I _ =>
      rw [Query.requests,Query.requests,final_trace]
      exact Ticket.suffix _ _ _ (submit_count N s hs hn D C R f _ _ _)
  · simp only [after,ite_eq_right hz,Query.requests]
    exact Ticket.empty _

theorem grid_budget (o : Option (Grid N s)) :
    Ticket.Budget ((finishGrid N s hs hn D C R o).requests f) (spare N s hs hn) := by
  cases o with
  | none => exact Ticket.empty _
  | some W => exact after_budget N s hs hn D C R f W

theorem collect_budget :
    ((collect N s hs hn D C x y).requests f).length + spare N s hs hn ≤
      (roster N s hs hn).length ^ 2 := by
  rw [collect_trace,List.length_map,spare]
  split
  next hz => exact asked_spare N s hs hn _ x y hz
  next hz =>
    have he : (roster N s hs hn).length = 1 := by
      have := count_pos N s hs hn
      omega
    have hb := asked_count N s hs hn (localService N s hs hn D C f) x y
    rw [he] at hb ⊢
    rw [Nat.add_zero,one_pow]
    exact hb.trans (show 1 + (1-1)^2 ≤ (1:ℕ) by decide)

theorem execute_budget :
    Ticket.Budget ((execute N s hs hn D C R x y).requests f)
      ((roster N s hs hn).length ^ 2) := by
  rw [execute,Query.requests_bind]
  refine Ticket.prepend _ _ (grid_budget N s hs hn D C R f
    ((collect N s hs hn D C x y).run f)) _ ?_ _ (collect_budget N s hs hn D C x y f)
  rw [collect_trace]
  intro i hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  rfl

end GI.Vector.Affine.Frame.Types
