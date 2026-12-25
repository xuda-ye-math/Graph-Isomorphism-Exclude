module

public import GIReduce.LogSquared.Classical.Minors
public import GIReduce.LogSquared.Classical.Search

@[expose] public section

/-!
# Orbit search with scalar minor requests
-/

namespace GI.LogSquared.Classical.Natural.Minors
open Module GI.FiniteAlgebra Submodule

variable {J : Type} {K V : Type*} [Group J] [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] (Q : ProjectiveRight K J V) (x : Dual K V)

open Counted (collect collect_spec)

def expand (s l : List J) : Plan J V (List J) :=
  (collect (fun g => .ask (.inv g) .done) s).bind fun t =>
  (collect (fun r => collect (fun a => .ask (.mul r a) .done) (s ++ t)) l).bind
    fun u => .done (l ++ u.flatten)

theorem expand_spec (s l : List J) :
    Checked Q x (expand s l) (Sift.expand s l) (s.length+l.length*(2*s.length)) := by
  have hi : ∀ g : J, Checked Q x (.ask (.inv g) .done) (g⁻¹ : J) 1 :=
    fun _ => ⟨rfl,le_rfl⟩
  have hm : ∀ r a : J, Checked Q x (.ask (.mul r a) .done) (r*a) 1 :=
    fun _ _ => ⟨rfl,le_rfl⟩
  have hinv := collect_spec hi s
  rw [Nat.mul_one] at hinv
  refine hinv.bind ?_
  have h := (collect_spec (fun r => collect_spec (hm r) (Sift.letters s)) l).map
    (fun t => l ++ t.flatten)
  rw [Nat.mul_one,Sift.letters_length] at h
  exact h.replace (by rw [Sift.expand,List.flatMap_def])

def keep (v : List V) (r : J) : List J → Plan J V (List J)
  | [] => .done []
  | t::l => (compare v t r).bind fun e => (keep v r l).bind fun u =>
      .done (if !e then t::u else u)

def thin (v : List V) : List J → Plan J V (List J)
  | [] => .done []
  | r::l => (thin v l).bind fun t => (keep v r t).bind fun u => .done (r::u)

def rounds (v : List V) (s : List J) : ℕ → Plan J V (List J)
  | 0 => .done [1]
  | i+1 => (rounds v s i).bind fun l => (expand s l).bind (thin v)

variable [DecidableEq (Dual K V)] {v : List V}

theorem keep_spec (hv : Spans K v) (r : J) (l : List J) :
    Checked Q x (keep v r l)
      (l.filter fun t => !equalLine (v.map (Dual.eval K V))
        ((dualAction Q).act t x) ((dualAction Q).act r x)) (l.length*v.length^2) := by
  induction l with
  | nil => exact Counted.ret _ _ _
  | cons t l ih =>
    rw [keep,List.filter_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (compare_spec Q x hv t r).bind ?_
    exact ih.map (fun u => if !equalLine (v.map (Dual.eval K V))
      ((dualAction Q).act t x) ((dualAction Q).act r x) then t::u else u)

variable [FiniteDimensional K V] {b : ℕ}

theorem thin_spec (hv : Spans K v) (hx : x ≠ 0)
    (hc : Covered ((dualAction Q).subspaces.act (K ∙ x)) b) (l : List J) :
    Checked Q x (thin v l) (discard (dualAction Q) (v.map (Dual.eval K V)) x l)
      (l.length*(b*v.length^2)) := by
  classical
  induction l with
  | nil => exact Counted.ret _ _ _
  | cons r l ih =>
    rw [thin,discard,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    refine ((keep_spec Q x hv r _).map (r :: ·)).relax (Nat.mul_le_mul_right _ ?_)
    have he := hv.image (Dual.eval K V) (bijective_dual_eval K V).2
    rw [discard_eq _ he hx]
    exact width _ _ hc (Sift.prune_nodup _ _ _)

def roundPrice (b a m : ℕ) := a+b*(2*a) + b*(1+2*a)*(b*m^2)

theorem rounds_spec (hv : Spans K v) (hx : x ≠ 0)
    (hc : Covered ((dualAction Q).subspaces.act (K ∙ x)) b) (s : List J) (i : ℕ) :
    Checked Q x (rounds v s i) (search (dualAction Q) (v.map (Dual.eval K V)) x s i)
      (i*roundPrice b s.length v.length) := by
  classical
  induction i with
  | zero => exact Counted.ret _ _ _
  | succ i ih =>
    rw [rounds,search,Nat.succ_mul]
    refine ih.bind ?_
    have hw : (search (dualAction Q) (v.map (Dual.eval K V)) x s i).length ≤ b := by
      have he := hv.image (Dual.eval K V) (bijective_dual_eval K V).2
      rw [search_eq _ he hx]
      exact width _ _ hc (Sift.stages_nodup _ _ _ _)
    unfold roundPrice
    refine ((expand_spec Q x s _).relax
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _)).bind ?_
    refine (thin_spec Q x hv hx hc _).relax (Nat.mul_le_mul_right _ ?_)
    rw [Sift.expand_length]
    exact Nat.mul_le_mul_right _ hw

end GI.LogSquared.Classical.Natural.Minors

