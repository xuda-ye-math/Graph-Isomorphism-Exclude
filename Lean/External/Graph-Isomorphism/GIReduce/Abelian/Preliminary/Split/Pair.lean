module

public import GIReduce.Abelian.Preliminary.Aggregate.Diagonal
public import GIReduce.Abelian.Preliminary.Cover.Pairs

@[expose] public section

/-!
# Diagonal restriction on the paired cover

Double the original permutation chart. The full inverse image of the
diagonal modulo the residual kernel is tested there, and a restriction
sift pulls its answer back into the coset of matched pairs.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful GI.FiniteAlgebra.Transport GI.Faithful.Linked.Presented.Side

variable {H : Type} [Group H] (L A : List H) (p : GeneratorCoset (H × H))
    {n : ℕ} (u : H →* Perm n) (hu : Function.Injective u)

def diagonal := Cover.question (productGenerators L L) (Paired.diagonalCoset A) p

def recover (a : Option (GeneratorCoset (H × H))) :=
  Cover.filter (productGenerators L L) p (productAction u u)
    (productAction_injective u u hu hu) a

variable {P U W : Type*} [Group P] [Group U] [Group W]
    (f : H →* P) (g : H →* U) (z : H →* W)

theorem doubled_ker (hL : listGroup L = g.ker) :
    listGroup (productGenerators L L) = (g.prodMap g).ker := by
  rw [listGroup_product,hL]
  ext x
  change g x.1 = 1 ∧ g x.2 = 1 ↔ (g x.1,g x.2) = ((1,1) : U × U)
  rw [Prod.ext_iff]

theorem recover_exact (S T : Set H) (hs : Aggregate.Separates f g z)
    (hL : listGroup L = g.ker) (hA : listGroup A = ⊤)
    (hp : p.solutions = pairedSet f S T)
    (a : Option (GeneratorCoset (H × H))) (ha : (diagonal L A p).Correct a) :
    answers (recover L p u hu a) = pairedSet z S T := by
  rw [recover,Cover.filter_exact (g.prodMap g) _ (Paired.diagonalCoset A) _ _ _
    (doubled_ker L g hL) a ha,hp,Paired.diagonalCoset_exact hA]
  ext x
  constructor
  · rintro ⟨⟨hx,hy,hf⟩,y,hy',he⟩
    change y.1 = y.2 at hy'
    have hg : g x.1 = g x.2 := by
      change (g y.1,g y.2) = (g x.1,g x.2) at he
      exact (congrArg Prod.fst he).symm.trans ((congrArg g hy').trans (congrArg Prod.snd he))
    exact ⟨hx,hy,(hs _ _).mp ⟨hf,hg⟩⟩
  rintro ⟨hx,hy,hz⟩
  obtain ⟨hf,hg⟩ := (hs _ _).mpr hz
  exact ⟨⟨hx,hy,hf⟩,(x.1,x.1),rfl,Prod.ext rfl hg⟩

end GI.Abelian.Preliminary.Split
