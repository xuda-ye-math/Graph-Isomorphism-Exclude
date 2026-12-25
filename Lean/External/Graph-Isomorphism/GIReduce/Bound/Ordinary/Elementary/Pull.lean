module

public import GIReduce.Bound.Ordinary.Elementary.Quotient

@[expose] public section

/-!
# Pullback of an untrusted quotient reply

Truncate the incoming generator list before lifting it. A generating
list for the full kernel is adjoined even if the visible quotient
coset consists of just one element. Compress on the source domain.
-/

namespace GI.Vector.Affine.Job.Through

open GI.Faithful GI.FiniteAlgebra Transport Dispatch.Result

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {f : N.G →* Perm m} (t : Through x f)

def back : Lifts f.rangeRestrict (listGroup N.gens) where
  pick := t.lift
  inside _ _ := N.generated ▸ Subgroup.mem_top _
  maps a _ := t.exact_lift a
  kernel := N.domain.reduce (N.lifts f).kernel
  kernel_eq := by
    rw [GI.Service.Domain.reduce_eq,Lifts.kernel_eq,MonoidHom.ker_rangeRestrict]

theorem back_short : t.back.kernel.length ≤ Fintype.card P ^ 2 := N.domain.reduce_bound _

def lifted (r : t.frame.Raw) : N.Raw :=
  t.back.pullAnswer 1 (t.frame.clip r).data

theorem lifted_length (r : t.frame.Raw) {a : GeneratorCoset N.G} (ha : t.lifted r = some a) :
    a.generators.length ≤ m*m + Fintype.card P^2 := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  have h := (t.frame.clip r).short b hb
  rw [Nat.card_fin] at h
  rw [Lifts.pull,List.length_append,List.length_map]
  exact Nat.add_le_add h t.back_short

theorem lifted_exact (r : t.frame.Raw) (hr : t.job.Good r) :
    answers (t.lifted r) = x.solutions := by
  have ht : RightSet (listGroup N.gens) (1 : N.G) = Set.univ := N.all_eq
  have h : answers (t.frame.clip r).data ⊆
      f.rangeRestrict '' RightSet (listGroup N.gens) (1 : N.G) := by
    erw [ht,Set.image_univ,Set.range_eq_univ.mpr f.rangeRestrict_surjective]
    exact Set.subset_univ _
  have he : answers (t.lifted r) = RightSet (listGroup N.gens) (1 : N.G) ∩
      f.rangeRestrict ⁻¹' answers (t.frame.clip r).data :=
    t.back.pullAnswer_exact 1 _ h
  have hq : answers (t.frame.clip r).data = t.job.solutions := t.job.clip_good r hr
  erw [he,ht,Set.univ_inter,hq,t.exact]

def pull (r : t.frame.Raw) : N.Raw :=
  ((leaf (extra := 0) (t.lifted r) rfl).shorten N.π N.points N.faithful N.full).answer

theorem pull_short (r : t.frame.Raw) (a : GeneratorCoset N.G) (ha : t.pull r = some a) :
    a.generators.length ≤ Nat.card P * Nat.card P :=
  (leaf (extra := 0) (t.lifted r) rfl).short N.π N.points N.faithful N.full ha

theorem pull_good (r : t.frame.Raw) (hr : t.job.Good r) : x.Good (t.pull r) :=
  ⟨((leaf (extra := 0) (t.lifted r) rfl).shorten N.π N.points N.faithful N.full).correct.trans
    (t.lifted_exact r hr),t.pull_short r⟩

end GI.Vector.Affine.Job.Through
