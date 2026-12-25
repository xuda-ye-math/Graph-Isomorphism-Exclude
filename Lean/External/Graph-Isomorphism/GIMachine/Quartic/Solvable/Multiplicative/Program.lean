module

public import GIMachine.Quartic.Solvable.Multiplicative.Kernel
public import GIMachine.Quartic.Binary.Combine

@[expose] public section

/-!
# Multiplicative transport on a faithful permutation base

Only the scalar operations and the character values on the given
generators are read. Products of the primary orders stay factored
until the binary Euclidean calculation. The reply is the complete
word of the specified transport algorithm, including the negative case.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

theorem available : Available := available_of_combine (@combine_word)

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
