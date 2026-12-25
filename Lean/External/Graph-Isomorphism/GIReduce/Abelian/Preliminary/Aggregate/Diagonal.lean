module

public import GIReduce.Abelian.Preliminary.Pull
public import GITheory.Abelian.Preliminary.Direct.Matching

@[expose] public section

/-!
# A single diagonal test after matching on the aggregate action

Use the original paired domain throughout. Simultaneous equality on
the two projected values is exactly equality modulo the centers, so
the resulting pairs can go straight to the equation routine.
-/

namespace GI.Abelian.Preliminary.Aggregate

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} {P U W : Type*} [Group H] [Group P] [Group U] [Group W]
    (f : H →* P) (g : H →* U) (z : H →* W)

def Separates := ∀ x y, f x = f y ∧ g x = g y ↔ z x = z y

theorem separates {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    [(product π e E).Normal] (q : H →* G)
    (hf : Presents q f (joint π e E)) (hg : Presents q g (residualMap π e E))
    (hz : Resolves q z (product π e (Direct.centers E))) : Separates f g z := by
  intro x y
  rw [hf x y,hg x y,joint_residual,hz x y]

def diagonal (u : List U) (p : GeneratorCoset (H × H)) : Test (U × U) :=
  ⟨p.project (g.prodMap g),Paired.diagonalCoset u⟩

theorem diagonal_exact (hs : Separates f g z) (S T : Set H)
    (p : GeneratorCoset (H × H)) (hp : p.solutions = pairedSet f S T)
    (L : Lifts (g.prodMap g) (listGroup p.generators))
    (u : List U) (hu : listGroup u = ⊤) (a : Option (GeneratorCoset (U × U)))
    (ha : (diagonal g u p).Correct a) :
    answers (L.pullAnswer p.rep a) = pairedSet z S T := by
  change answers a = (p.project (g.prodMap g)).solutions ∩ (Paired.diagonalCoset u).solutions at ha
  rw [GeneratorCoset.project_correct,Paired.diagonalCoset_exact hu] at ha
  have hsub : answers a ⊆ (g.prodMap g) '' p.solutions := ha ▸ Set.inter_subset_left
  have h := L.pullAnswer_exact p.rep a hsub
  change _ = p.solutions ∩ (g.prodMap g) ⁻¹' answers a at h
  rw [ha,hp] at h
  refine h.trans ?_
  ext x
  constructor
  · rintro ⟨⟨h₁,h₂,hf⟩,_,hg⟩
    exact ⟨h₁,h₂,(hs _ _).mp ⟨hf,hg⟩⟩
  rintro ⟨h₁,h₂,hz⟩
  obtain ⟨hf,hg⟩ := (hs _ _).mpr hz
  exact ⟨⟨h₁,h₂,hf⟩,⟨x,⟨h₁,h₂,hf⟩,rfl⟩,hg⟩

theorem failed (hs : Separates f g z) (S T : Set H) (he : pairedSet f S T = ∅) :
    pairedSet z S T = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨h₁,h₂,hz⟩
  have h : x ∈ pairedSet f S T := ⟨h₁,h₂,((hs _ _).mpr hz).1⟩
  rw [he] at h
  exact h

end GI.Abelian.Preliminary.Aggregate
