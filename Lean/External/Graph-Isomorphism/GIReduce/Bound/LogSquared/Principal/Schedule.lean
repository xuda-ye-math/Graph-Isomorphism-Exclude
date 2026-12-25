module

public import GIReduce.Bound.LogSquared.Wide.Fragment

@[expose] public section

/-!
# Substitution of an adaptive series of fragments

A fragment may answer a local question by a finite program containing
recursive calls. The series records the concatenation of all actual
visits. Guard, cost and fourth-power obligations are exposed on this
single realized trace, including when some replies are invalid.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Principal

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d w u : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (reply (F := R) (c := C) (w := w) (u := u)) x)
    {I α : Type} {Reply : I → Type}

structure Schedule (Reply : I → Type) where
  good : ∀ z, Reply z → Prop
  guard : I → Prop
  mass : I → ℕ
  work : I → ℕ
  calls : I → ℕ
  part : ∀ z, Fragment go (Reply z) (good z) (guard z) (mass z) 0 (work z) (calls z)

namespace Schedule

variable {go} (S : Schedule go Reply) (p : Query Reply α) (f : Inputs R C w u)

def apply (z : I) := (S.part z).body

def answer := Query.induced S.apply f

def trace := p.requests (S.answer f)

def visits := (S.trace p f).flatMap fun z => (S.part z).visits f

def Runs := ∀ z ∈ S.trace p f, S.guard z

theorem valid (hr : S.Runs p f) (hf : Checks f (p.substitute S.apply))
    (hv : ∀ z ∈ S.visits p f, Checks f (go z) → B.Good (B.next x z) ((go z).run f))
    (z : I) (hz : z ∈ S.trace p f) :
    S.good z (S.answer f z) := by
  apply (S.part z).valid f (hr z hz)
  · unfold Checks at hf
    rw [Query.requests_substitute] at hf
    exact fun u hu => hf u (List.mem_flatMap.mpr ⟨z,hz,hu⟩)
  exact fun u hu => hv u (List.mem_flatMap.mpr ⟨z,hz,hu⟩)

variable (l : List I) (hl : ∀ z ∈ l, S.guard z)

include hl in
theorem list_cost :
    (l.map (fun z => (S.apply z).localCost f)).sum ≤
      (l.map S.work).sum + ((l.flatMap fun z => (S.part z).visits f).map
        (fun y => (go y).localCost f)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons z u ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append]
    exact (Nat.add_le_add ((S.part z).localCost f (hl z List.mem_cons_self))
      (ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm)))).trans_eq (by ac_rfl)

include hl in
theorem list_length :
    (l.flatMap fun z => (S.apply z).requests f).length ≤
      (l.map S.calls).sum + ((l.flatMap fun z => (S.part z).visits f).map
        (fun y => ((go y).requests f).length)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons z u ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append]
    exact (Nat.add_le_add ((S.part z).requests f (hl z List.mem_cons_self))
      (ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm)))).trans_eq (by ac_rfl)

include hl in
theorem list_fourth :
    ((l.flatMap fun z => (S.part z).visits f).map
      (fun y => B.mass (B.next x y)^4)).sum ≤ (l.map fun z => (S.mass z : ℝ)^4).sum := by
  induction l with
  | nil => exact le_rfl
  | cons z u ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    refine add_le_add ?_ (ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm)))
    simpa using (S.part z).fourth f (hl z List.mem_cons_self)

end Schedule

end GI.LogSquared.Wide.Principal
