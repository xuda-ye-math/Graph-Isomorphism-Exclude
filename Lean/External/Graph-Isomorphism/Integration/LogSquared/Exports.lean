module

public import Integration.LogSquared.Main
public import Integration.LogSquared.PrimitiveOrder
public import Integration.LogSquared.Polar
public import Integration.LogSquared.Selected
public import Isomorphism.LogSquared.LeafRAM.Programs
public import Isomorphism.LogSquared.LeafRAM.SourceWidth
public import Isomorphism.LogSquared.QuotientRAM.Elementary
public import Isomorphism.LogSquared.QuotientRAM.MapForward
public import Isomorphism.LogSquared.AlphabetRAM.Program
public import Isomorphism.LogSquared.ModuleRAM.Program
public import Isomorphism.LogSquared.DualRAM.Program
public import Isomorphism.LogSquared.InnerRAM.Program
public import Isomorphism.LogSquared.MinimalRAM.Program
public import Isomorphism.LogSquared.QuotientRAM.SylowAction
public import Isomorphism.LogSquared.QuotientRAM.FactorRequest
public import Isomorphism.LogSquared.QuotientRAM.OrbitProgram
public import Isomorphism.LogSquared.QuotientRAM.Aligned
public import Isomorphism.LogSquared.LeafRAM.AllVectors
public import Isomorphism.LogSquared.LeafRAM.SlotProgram
import Integration.LogSquared.StringProvider
import Integration.LogSquared.Heavy

/-!
# Public services for the excluded-subdivision argument

The explicit service is uniform over all three tags. The leaf service
uses the numerical slot condition at each fixed exponent, before any
permutation source is substituted. The bit programs in this service handle
label data, projections, fourth powers, transitions and projective matching.
`GI.LogSquared.QuotientChief.uniform` also provides chief series for arbitrary
permutation sections. `GI.LogSquared.QuotientChief.Piece.uniform` lists
all simple factors of a specified nonabelian chief section. The abelian
branch computes a basis and the conjugation matrices. Constructive membership
returns a reusable straight-line program on the original generators. This
also gives forward evaluation on a quotient from the generator images.
For a simple constituent of finitely many copies of a conjugation
section, `Root.section_indices` bounds the product of minimum indices
and the sum of their logarithms over all original slots of the computed
leaf, retaining multiplicities. Only that estimate uses the source.
`Root.tensorProgram` also produces ambient tensor coordinates and
short dual lines directly from a positive simple module, before imposing
any numerical bound on the slots. The inner-action test and the list of
all nonabelian minimal normal
subgroups use two generator lists for the input section. The inner-action
test also reads the images of its generators. These operations have
polynomial cost and require no classification input. The Sylow lifting
lemma supplies the existential step for abelian primary quotients.
-/
set_option autoImplicit false

namespace GI

open LogSquared LogSquared.Models LogSquared.Wide.Wire.LeafPlay

public theorem log_squared_services_of_cfsg (h : CFSG) :
    Explicit.Uniform ∧ ∀ k : ℕ, Programs h native_covers native_polar k :=
  ⟨log_squared_explicit_of_cfsg h,install h native_covers native_polar⟩

private theorem vector_programs (h : CFSG) (k : ℕ) :
    VectorTransport k ∧ AllVectors k := by
  obtain ⟨_,_,win⟩ := Faithful.Window.HJ.provider
  have render : LogSquared.Wide.Wire.RecoveryPlay.Renders :=
    LogSquared.Wide.Wire.native_renders h
  obtain ⟨_,⟨S⟩⟩ := LogSquared.Wide.Wire.LinearPlay.graph_and_child h native_covers
    native_polar win render
  exact ⟨vectors h native_covers native_polar k render (l := 38) S,
    all_vectors h native_covers native_polar k render (l := 38) S⟩

/-- For the full vector comparison the group on the faithful domain has
the indicated composition bound. The slot hypothesis is numerical and
uses the original simple factors, with no permutation-source argument. -/
public theorem log_squared_vectors_of_cfsg (h : CFSG) (k : ℕ) :
    VectorTransport k :=
  (vector_programs h k).1

/-- The same homogeneous leaf service accepts both zero and nonzero
vectors, including the case of an empty transporter. -/
public theorem log_squared_all_vectors_of_cfsg (h : CFSG) (k : ℕ) :
    AllVectors k :=
  (vector_programs h k).2

end GI
