module

public import GIMachine.Quartic.Affine.Norm.Relevant
public import GIMachine.Quartic.Affine.Norm.Merge
public import GIMachine.Quartic.Affine.Norm.Lift

@[expose] public section

/-!
# Norm preimages from ordered roots of binomials

This is the exact algorithm in `FiniteAlgebra.normPreimage`. The only
factorization interface is for prime-degree binomials in the top field.
The input unit, intermediate units and returned unit all use the same
basis. Both large group orders and every exponent derived from them
stay in binary throughout.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination
open First.Quartic.Inflation.Solvable.Multiplicative

theorem Visible.normPreimageBinary {α : Type} {Γ : Context α} {p e : α → ℕ}
    [∀ a, Fact (p a).Prime] {K L : α → Type} [∀ a, Field (K a)] [∀ a, Field (L a)]
    [∀ a, Algebra (K a) (L a)] [∀ a, DecidableEq (L a)] [∀ a, Finite (L a)]
    [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    (h : Visible Γ b) (roots : BinomialRoots) {m N M : α → ℕ} (v : ∀ a, (K a)ˣ)
    (hv : Word Γ (fun a => unitWord (b a) (includeUnits (K a) (L a) (v a))))
    (hm : Num Γ m) (hN : Word Γ (fun a => Binary.code (N a)))
    (hM : Word Γ (fun a => Binary.code (M a))) :
    Word Γ (fun a => unitWord (b a) (normPreimage (p a) (b a) (m a) (N a) (M a) (v a))) := by
  let f := fun a => liftPrime (p a) (b a) (N a) (M a) (v a)
  let l := fun a => relevant (m a)
  let n := fun a => (l a).length
  have hl := Norm.relevant_word hm
  have hr := values hl
  have hf : Word (Γ.bindFin n) (fun z => unitWord (b z.1) (f z.1 ((l z.1).get z.2))) :=
    (h.liftFin n).lift (K := fun z => K z.1) roots hr
      (fun z => Norm.prime_of_mem (List.get_mem _ _)) (fun z => v z.1)
      (hv.liftFin n) (hN.liftFin n) (hM.liftFin n)
  exact h.unitData.mergeBinary h.unitInverse (fun a => includeUnits (K a) (L a) (v a))
    f l hv (Binary.ofNum hm) hN hl hf

theorem normPreimage_of_roots (roots : BinomialRoots) : NormPreimage := by
  intro α Γ p e inst K L fieldK fieldL alg dec fin base b h m i v hv hm hi
  have hp := Binary.ofNum h.prime
  have one := Binary.ofNum (Num.const Γ 1)
  have hN := Binary.sub (Binary.pow hp hi) one
  have hM := Binary.sub (Binary.pow hp h.size) one
  exact h.normPreimageBinary roots v hv hm hN hM

end GI.RAM.Quartic.Nonunit
