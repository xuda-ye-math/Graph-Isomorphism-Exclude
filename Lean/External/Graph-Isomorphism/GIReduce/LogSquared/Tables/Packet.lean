module

public import GIReduce.LogSquared.Tables.Preimage
public import GIReduce.Table.Payload

@[expose] public section

/-!
# A compact intersection on the actual row group

The numbered source has one point per block and one faithful copy
per block. The same presentation works when the base degree is zero.
The quotient parameter stays d even for more than d blocks.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {q d k s : ℕ}
    (W : Subgroup (Equiv.Perm (Fin q)))
    (R : Numbered k s G) (l : List (Equiv.Perm (Fin q))) (hl : ∀ π, π ∈ l ↔ π ∈ W)
    (μ : G →* L) (rels : List G) (hr : listGroup rels = μ.ker)
    (hg : GammaHat d L) (hw : GammaHat d W)
    (a b : GeneratorCoset (Wreath G (Fin q))) (ha : Inside W a) (hb : Inside W b)

def numbered : Numbered (q + q*s) (q + q*s) (outerGroup G W) where
  action := (Wreath.numbered q R.action).comp (outerGroup G W).subtype
  injective := (Wreath.numbered_injective q R.action R.injective).comp
    (outerGroup G W).subtype_injective
  gens := inside _ _ (generators_eq W R.generated hl)
  generated := inside_generates _ _ _
  classBound := GammaHat.of_injective
    ((Wreath.numbered q R.action).comp (outerGroup G W).subtype)
    ((Wreath.numbered_injective q R.action R.injective).comp (outerGroup G W).subtype_injective)
    (GammaHat.perm (by simp))

def ask : Internal d :=
  (numbered W R l hl).internal (collapse W μ) (relations W μ rels hr)
    (relations_eq W μ rels hr) (outer_class W hg hw)
    (liftCoset W μ rels hr a ha) (liftCoset W μ rels hr b hb)
    (full W μ rels hr a ha) (full W μ rels hr b hb)

theorem compact : (ask W R l hl μ rels hr hg hw a b ha hb).Compact :=
  (numbered W R l hl).internal_compact _ _ _ _ _ _ _ _

theorem size : (ask W R l hl μ rels hr hg hw a b ha hb).measure ≤ (q + q*s + 2)^5 :=
  (numbered W R l hl).internal_length _ _ _ _ _ _ _ _

def read (z : (ask W R l hl μ rels hr hg hw a b ha hb).Reply) :
    Answer (Wreath G (Fin q)) :=
  ((numbered W R l hl).recover z).map (GeneratorCoset.project (outerGroup G W).subtype)

theorem read_exact (z : (ask W R l hl μ rels hr hg hw a b ha hb).Reply)
    (hz : (ask W R l hl μ rels hr hg hw a b ha hb).Good z) :
    (GeneratorCoset.interpret (read W R l hl μ rels hr hg hw a b ha hb z)).solutions =
      Wreath.map (Fin q) μ ⁻¹' ((a.project (Wreath.map (Fin q) μ)).solutions ∩
        (b.project (Wreath.map (Fin q) μ)).solutions) :=
  unpack W μ rels hr a ha b hb _ ((numbered W R l hl).internal_recover _ _ _ _ _ _ _ _ z hz)

end GI.LogSquared.Star
