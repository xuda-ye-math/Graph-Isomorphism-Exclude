module

public import GIReduce.Vector.Affine.Descent.Residual
public import GIReduce.Query

@[expose] public section

/-!
# Bounded responses without semantic assumptions

A call on a simple quotient may be answered incorrectly. Truncating the
generators protects every later affine input. To descend from a successful
quotient one needs soundness on the given coset only. This is tested on
the representative and on each generator, with no completeness test.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
  {N : Frame.{0,0} p P d}

namespace Frame

abbrev Raw (N : Frame.{0,0} p P d) := Option (GeneratorCoset N.G)

structure Clipped (N : Frame.{0,0} p P d) where
  data : N.Raw
  short : ∀ b, data = some b → b.generators.length ≤ Nat.card P * Nat.card P

def reject (N : Frame.{0,0} p P d) : N.Clipped :=
  ⟨none,fun _ h => by contradiction⟩

def clip (N : Frame.{0,0} p P d) (r : N.Raw) : N.Clipped where
  data := r.map fun b => ⟨b.generators.take (Fintype.card P * Fintype.card P),b.rep⟩
  short _ hr := by
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.length_take,Nat.card_eq_fintype_card]
    exact min_le_left _ _

theorem clip_eq (r : N.Raw)
    (h : ∀ b, r = some b → b.generators.length ≤ Nat.card P * Nat.card P) :
    (N.clip r).data = r := by
  cases r with
  | none => rfl
  | some b =>
    simp only [Nat.card_eq_fintype_card] at h
    simp only [clip,Option.map_some,List.take_of_length_le (h b rfl)]

end Frame

namespace Job

variable (x : Job N)

def Good (r : N.Raw) : Prop :=
  answers r = x.solutions ∧
    ∀ b, r = some b → b.generators.length ≤ Nat.card P * Nat.card P

def Exact (r : N.Clipped) : Prop := answers r.data = x.solutions

theorem clip_good (r : N.Raw) (h : x.Good r) : x.Exact (N.clip r) := by
  rw [Exact,Frame.clip_eq r h.2]
  exact h.1

def fromReply (r : x.Reply) : N.Clipped := ⟨r.answer,r.short⟩

theorem fromReply_exact (r : x.Reply) : x.Exact (x.fromReply r) := r.correct

def Valid (b : GeneratorCoset N.G) : Prop :=
  x.f b.rep = x.target ∧ ∀ g ∈ b.generators, x.f g = 0

instance validTest (b : GeneratorCoset N.G) : Decidable (x.Valid b) := by
  letI := N.coords.decEq
  unfold Valid
  infer_instance

theorem valid_iff (b : GeneratorCoset N.G) :
    x.Valid b ↔ b.solutions ⊆ x.solutions := by
  constructor
  · rintro ⟨hr,hg⟩ g h
    have hk : listGroup b.generators ≤ N.action.cocycleKernel x.f x.cocycle :=
      (Subgroup.closure_le _).mpr fun a ha => hg a ha
    exact ((N.action.cocycle_fiber x.f x.cocycle b.rep g).mp (hk (mem_rightSet.mp h))).trans hr
  intro h
  have hr : x.f b.rep = x.target := h (mem_rightSet_self _ _)
  refine ⟨hr,fun g hg => ?_⟩
  have he : x.f (g*b.rep) = x.target :=
    h ((mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hg))
  have ht := (N.action.cocycle_fiber x.f x.cocycle b.rep (g*b.rep)).mpr (he.trans hr.symm)
  rwa [mul_inv_cancel_right] at ht

end Job
end GI.Vector.Affine
