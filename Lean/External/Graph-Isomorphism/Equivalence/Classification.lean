module

public import Equivalence.Families
import CFSG.Certified.Classification

/-!
# Discharging the graph library's classification input

AxiomMath/CFSG, revision b78a4e29973b8eaa19bd9f951f597338d80ff356,
provides the certified theorem in the Tau Ceti convention. The private
import keeps its implementation out of the public interface. The argument
from that statement to the local list is proved in Equivalence.Families.
-/

namespace GI.Equivalence

/-- AxiomMath's certified theorem, restated using Tau Ceti's own
definitional unfolding of the indexed classification statement. -/
public theorem axiomMath : TauCeti.ClassificationStatement.{0} :=
  TauCeti.classificationStatement_iff.mpr fun T _ _ _ =>
    _root_.CFSG.Certified.classification_finite_simple_groups T

/-- A closed proof of the exact classification proposition used by GI. -/
public theorem classification : GI.CFSG := of_classification axiomMath

end GI.Equivalence
