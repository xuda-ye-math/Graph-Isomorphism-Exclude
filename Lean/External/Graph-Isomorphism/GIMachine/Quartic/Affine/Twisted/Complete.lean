module

public import GIMachine.Quartic.Affine.Twisted.Result
public import GIMachine.Quartic.Affine.Factor.Roots
public import GIMachine.Quartic.Affine.Norm.Result

@[expose] public section

/-!
# The self-centralizing field algorithm

The ordered binomial factorization supplies the norm preimage required
in the unit branch. The resulting algorithm takes precisely the two
visible algebras and the input embedding columns.
-/

namespace GI.RAM.Quartic.Nonunit

theorem twisted : Twist :=
  twisted_of (normPreimage_of_roots binomialRoots)

end GI.RAM.Quartic.Nonunit
