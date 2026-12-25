module

public import GIReduce.Bound.Height.Align.Price

@[expose] public section

/-!
# Completing a perfect layer

At the first stage the residual group is precisely the old denominator.
Agreement modulo this group already puts the first lift in the other
input coset. Return the first projection with one final compression.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Linked GI.Faithful.Layer

variable {d : ℕ} {j : Internal d}

def readFirst (j : Internal d) (a : PairedAnswer j) : j.Reply :=
  a.map (fun z => Slice.upperShort (j := j) (z.project (MonoidHom.fst _ _)))

theorem readFirst_short (a : PairedAnswer j) : Tables.Compact j.degree (readFirst j a) := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact Slice.upperShort_bound _

theorem readFirst_exact (a : PairedAnswer j) :
    values (readFirst j a) = (MonoidHom.fst _ _) '' values a := by
  cases a with
  | none => exact (Set.image_empty _).symm
  | some z =>
    let p := MonoidHom.fst j.cover.group j.cover.group
    change (Slice.upperShort (j := j) (z.project p)).solutions = p '' z.solutions
    rw [Slice.upperShort_exact,GeneratorCoset.project_correct]

theorem readFirst_good (R : Slice j.base) (hr : R.group ≤ listGroup j.right.generators)
    (a : PairedAnswer j)
    (ha : values a = pairedSet R.pairMap j.left.solutions j.right.solutions) :
    j.Good (readFirst j a) := by
  refine ⟨(readFirst_exact a).trans ?_,readFirst_short a⟩
  rw [ha]
  ext g
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv,he⟩,rfl⟩
    have hu' : u*v⁻¹ ∈ listGroup j.right.generators :=
      hr ((R.agree_pair u v).mp he)
    have hm : u*v⁻¹*(v*j.right.rep⁻¹) ∈ listGroup j.right.generators :=
      (listGroup j.right.generators).mul_mem hu' hv
    rw [← mul_assoc,inv_mul_cancel_right] at hm
    exact ⟨hu,hm⟩
  exact fun h => ⟨(g,g),⟨h.1,h.2,rfl⟩,rfl⟩

variable (F : Frame j) (ht : F.top.ker = F.kernel) (fee : ℕ)

noncomputable def early : Query (fun q : (F.earlyStage ht).Job => q.Reply) j.Reply :=
  ((F.earlyStage ht).solve fee).bind (fun a => .charge fee (.done (readFirst j a)))

variable (f : ∀ q : (F.earlyStage ht).Job, q.Reply)

theorem early_requests :
    (F.early ht fee).requests f = ((F.earlyStage ht).solve fee).requests f := by
  simp [early,Query.requests]

theorem early_good (hf : ∀ q ∈ (F.early ht fee).requests f, q.Good (f q)) :
    j.Good ((F.early ht fee).run f) := by
  rw [F.early_requests] at hf
  rw [early,Query.run_bind]
  exact readFirst_good (Slice.start j.base) j.right_full _
    ((F.earlyStage ht).solve_exact fee f _ (F.early_remainder ht) hf)

theorem early_short : Tables.Compact j.degree ((F.early ht fee).run f) := by
  rw [early,Query.run_bind]
  exact readFirst_short _

theorem early_price :
    (F.early ht fee).localCost f ≤ 5*fee ∧
    (F.earlyStage ht).Shape ((F.early ht fee).requests f) := by
  rw [F.early_requests]
  refine ⟨?_,(F.earlyStage ht).solve_shape _ _⟩
  have h := ((F.earlyStage ht).solve_price fee f).1
  simp only [early,Query.localCost_bind,Query.localCost]
  omega

end GI.Faithful.Ordinary.Frame
