module

public import GIMachine.Quartic.Solvable.Multiplicative.Best

@[expose] public section

/-!
# The ordered product of paired primary elements

The projection to the source may be noncommutative. Both products
therefore use the order of the prime list, even for the scalar image.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {α : Type} {Γ : Context α}

theorem Data.prod_map {K A : α → Type} [∀ a, Group (K a)] {code : ∀ a, K a → Bits}
    (D : Data Γ K code) (l : ∀ a, List (A a)) (g : ∀ a, A a → K a)
    (hl : Num Γ (fun a => (l a).length))
    (hg : Word (Γ.bindFin (fun a => (l a).length)) (fun z => code z.1 (g z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => code a ((l a).map (g a)).prod) := by
  apply D.prod (fun a => (l a).map (g a)) (hl.congr (fun a => (List.length_map _).symm))
  let i := fun z : Σ a, Fin ((l a).map (g a)).length =>
    (⟨z.1,z.2.cast (List.length_map (g z.1))⟩ : Σ a, Fin (l a).length)
  apply (hg.pull (Δ := Γ.bindFin (fun a => ((l a).map (g a)).length)) i id
    (by rintro (_|_) _ <;> rfl)).congr
  intro z
  simp [i]

namespace Inputs

variable {v : α → View} {s : ∀ a, List (v a).G}
    {H : α → Type} [∀ a, CommGroup (H a)] [∀ a, Finite (H a)] [∀ a, DecidableEq (H a)]
    {f : ∀ a, (v a).G →* H a} {encode : ∀ a, H a → Bits}
    (I : Inputs Γ v s f encode)

include I

theorem generator :
    Word Γ (fun a => source (v a) (imagePair (v a).n (pairs (s a) (f a))).1) ∧
    Word Γ (fun a => encode a (imagePair (v a).n (pairs (s a) (f a))).2) := by
  let l := fun a => smallPrimes (v a).n
  let p := fun a => part (v a).n.factorial (pairs (s a) (f a))
  have h := primes I.degree
  have hl := Restrict.count_num h
  obtain ⟨u,w⟩ := (I.liftFin (fun a => (l a).length)).parts (values h)
    (fun z => (mem_smallPrimes.mp (List.get_mem _ _)).1)
  refine ⟨((source_data v I.degree).prod_map l (fun a => Prod.fst ∘ p a) hl u).congr ?_,
    (I.scalar.prod_map l (fun a => Prod.snd ∘ p a) hl w).congr ?_⟩
  · intro a
    exact congrArg (source (v a))
      (List.prod_map_hom (l a) (p a) (MonoidHom.fst (v a).G (H a)))
  intro a
  exact congrArg (encode a)
    (List.prod_map_hom (l a) (p a) (MonoidHom.snd (v a).G (H a)))

theorem power_relation :
    Word Γ (fun a => source (v a) ((imagePair (v a).n (pairs (s a) (f a))).1 ^
      imageOrder (v a).n (pairs (s a) (f a)))) :=
  (source_data v I.degree).pow_list _ _ I.generator.1 I.sizes_word

theorem contains (y : ∀ a, H a) (hy : Word Γ (fun a => encode a (y a))) :
    Num Γ (fun a => Image.bit (y a ^ imageOrder (v a).n (pairs (s a) (f a)) = 1)) :=
  I.scalar.compare _ _ (I.scalar.pow_list y _ hy I.sizes_word) I.scalar.one

end Inputs
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
