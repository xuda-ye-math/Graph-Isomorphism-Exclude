module

public import GIReduce.Abelian.Preliminary.Stage

@[expose] public section

/-!
# A common equation endpoint for the two preliminary reductions

The paired set may have different representatives in a chart even
when the denoted elements agree. The last operation enforces equality
after denotation and projects back to the original chart.
-/

namespace GI.Abelian.Preliminary

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H P U : Type} [Group H] [Group P] [Group U]
    {G C : Type*} [Group G] [Group C] (q : H →* G)
    (z : H →* C) (Z : Subgroup G)

def Resolves := ∀ x y, z x = z y ↔ q x * (q y)⁻¹ ∈ Z

theorem Resolves.respects (h : Resolves q z Z) {x y : H} (he : q x = q y) :
    z x = z y :=
  (h x y).mpr (by rw [he,mul_inv_cancel]; exact Z.one_mem)

theorem aligned_pair (h : Resolves q z Z) (S T : Set H)
    (p : GeneratorCoset (H × H)) (hp : p.solutions = pairedSet z S T) :
    Stage.Aligned q Z p := by
  intro x hx
  rw [hp] at hx
  exact (h x.1 x.2).mp hx.2.2

theorem paired_exit (h : Resolves q z Z) (S T : Set H) :
    q '' (Prod.fst '' (pairedSet z S T ∩ (equalPairs q q : Set (H × H)))) =
      q '' S ∩ q '' T := by
  ext a
  constructor
  · rintro ⟨_,⟨p,⟨hp,he⟩,rfl⟩,rfl⟩
    exact ⟨⟨p.1,hp.1,rfl⟩,⟨p.2,hp.2.1,((mem_equalPairs _ _ _).mp he).symm⟩⟩
  rintro ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  exact ⟨x,⟨(x,y),⟨⟨hx,hy,h.respects q z Z he.symm⟩,he.symm⟩,rfl⟩,rfl⟩

theorem paired_empty (h : Resolves q z Z) (S T : Set H)
    (he : pairedSet z S T = ∅) : q '' S ∩ q '' T = ∅ := by
  rw [← paired_exit q z Z h,he]
  simp

def close (p : Option (GeneratorCoset (H × H))) :
    Query (@Stage.Reply H P U) (Option (GeneratorCoset H)) :=
  match p with
  | none => .done none
  | some c => .ask (.centers c) (fun a => .done (exit a))

variable (service : ∀ x : Stage H P U, x.Reply)

theorem close_exact (h : Resolves q z Z) (S T : Set H)
    (p : Option (GeneratorCoset (H × H))) (hp : answers p = pairedSet z S T)
    (hr : ∀ x ∈ (close p).requests service, Stage.Good q Z x (service x)) :
    q '' answers ((close p).run service) = q '' S ∩ q '' T := by
  cases p with
  | none =>
    rw [paired_empty q z Z h S T hp.symm]
    exact Set.image_empty _
  | some p =>
    change p.solutions = _ at hp
    have hx := hr (.centers p) List.mem_cons_self (aligned_pair q z Z h S T p hp)
    let t : Option (GeneratorCoset (H × H)) := service (.centers p)
    change answers t = _ at hx
    change q '' answers (exit t) = _
    rw [exit_exact,hx,hp]
    exact paired_exit q z Z h S T

end GI.Abelian.Preliminary
