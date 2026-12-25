module

public import GIReduce.LogSquared.Classical.Minors
public import GITheory.LogSquared.Classical.DistinctLines

@[expose] public section

/-!
# Scalar comparisons between different orbits
-/

namespace GI.LogSquared.Classical.Twist.Data.Distinct
open Module Natural

variable {E V : Type} [Field E] [DecidableEq E] [AddCommGroup V] [Module E V]

abbrev Key (E V : Type) [Field E] [AddCommGroup V] [Module E V] :=
  Dual E V × Dual E V × V × V

abbrev Plan (E V : Type) [Field E] [AddCommGroup V] [Module E V] :=
  Query (fun _ : Key E V => Bool)

def scalar (p : Key E V) := Minors.minor p.1 p.2.1 p.2.2.1 p.2.2.2

def compare (v : List V) (f g : Dual E V) : Plan E V Bool :=
  (Counted.collect (fun a => Counted.collect (fun b => .ask (f,g,a,b) .done) v) v).bind
    fun t => .done (t.all fun r => r.all id)

def repeats (v : List V) (f : Dual E V) (l : List (Dual E V)) : Plan E V Bool :=
  (Counted.collect (compare v f) l).bind fun t => .done (t.any id)

def prune (v : List V) : List (Dual E V) → Plan E V (List (Dual E V))
  | [] => .done []
  | x :: xs => (repeats v x xs).bind fun b => (prune v xs).bind fun r =>
      .done (if b then r else x :: r)

variable [DecidableEq (Dual E V)] {v : List V} (hv : Spans E v)

include hv

theorem compare_spec (f g : Dual E V) :
    Counted scalar (compare v f g) (equalLine (v.map (Dual.eval E V)) f g) (v.length^2) := by
  have he (a b : V) : Counted scalar (.ask (f,g,a,b) .done) (Minors.minor f g a b) 1 :=
    ⟨rfl,le_rfl⟩
  have h := (Counted.collect_spec (fun a => Counted.collect_spec (he a) v) v).map
    (fun t => t.all fun r => r.all id)
  rw [Nat.mul_one,← sq] at h
  refine h.replace ?_
  rw [← Minors.cross hv]
  simp [List.all_map,Function.comp_def]

theorem repeats_spec (f : Dual E V) (l : List (Dual E V)) :
    Counted scalar (repeats v f l) (l.any (equalLine (v.map (Dual.eval E V)) f))
      (l.length*v.length^2) := by
  refine ((Counted.collect_spec (compare_spec hv f) l).map (fun t => t.any id)).replace ?_
  simp [List.any_map]

theorem prune_spec (l : List (Dual E V)) :
    Counted scalar (prune v l) (uniqueLines (v.map (Dual.eval E V)) l)
      (l.length^2*v.length^2) := by
  induction l with
  | nil => exact Counted.ret _ _ _
  | cons x l ih =>
    rw [prune,uniqueLines,List.length_cons]
    refine Counted.relax ((repeats_spec hv x l).bind (ih.map (fun t =>
      if l.any (equalLine (v.map (Dual.eval E V)) x) then t else x :: t))) ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end GI.LogSquared.Classical.Twist.Data.Distinct
