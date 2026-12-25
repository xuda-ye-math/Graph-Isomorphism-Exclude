module

public import GIReduce.Abelian.Preliminary.Cheap
public import GIReduce.Abelian.Preliminary.Quartic.Match.Numbered
public import GIReduce.Abelian.Types.ReadTop
public import GIReduce.Abelian.Types.ChartAnswer

@[expose] public section

/-!
# Normalizing two synchronized cosets without a coordinate hypothesis

The simultaneous subgroup projects onto the entire joint top. Its
kernel on that top can have proper coordinate images. The paired
algorithm only needs a common top and a trivial-top representative.
We retain the full preimage on the second side throughout.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Request

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H G Q : Type} [Group H] [Group G] [Group Q] (r : Request H)
    (θ : H →* Q) (L : Lifts θ r.left)

def pairTest : Test H :=
  ⟨firstCopy (r.rebase θ L),(r.rebase θ L).second⟩

variable (q : H →* G) (π : G →* Q) (hθ : θ = π.comp q) (hf : r.left.map θ = ⊤)

include hθ hf in
theorem pairTest_normal :
    let z := r.pairTest θ L
    (Match.side q z.left).map π = (Match.side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1 := by
  have ht := r.normalized_top θ L q π hθ hf
  obtain ⟨hl,hr⟩ := r.rebase_images θ L q π hθ hf
  refine ⟨?_,rfl,?_⟩
  · change ((r.rebase θ L).left.map q).map π = ((r.rebase θ L).right.map q).map π
    rw [hl,hr,restrict_map ht.limits.1,restrict_map ht.limits.2]
  · change π (q (r.second.rep * (r.anchor θ L)⁻¹)) = 1
    rw [map_mul,map_inv,map_mul,map_inv,ht.same,mul_inv_cancel]

theorem pairTest_full (h : r.Full q) :
    q.ker ≤ listGroup (r.pairTest θ L).right.generators := (r.full_iff q).mp h

include hθ hf in
theorem pairTest_sound (h : r.Full q) (a : Tables.Answer H)
    (ha : (r.pairTest θ L).Correct a) :
    r.Good q (r.restore θ L a) := by
  apply r.rebase_answer θ L q π hθ hf
  let b := r.rebase θ L
  have hc : answers a = (firstCopy b).solutions ∩ b.second.solutions := ha
  have hs : q ⁻¹' (q '' b.second.solutions) = b.second.solutions :=
    r.rebase_full q θ L h
  change q '' answers a = b.target q
  rw [hc,← hs,Set.image_inter_preimage,firstCopy_image]
  rfl

end GI.Abelian.Preliminary.Request

namespace GI.Abelian.Types.ChartAnswer

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Service

variable {D U G P X Y : Type} [Group D] [Group U] [Group G] [Group P]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : D →* U) (φ : U →* P) (s : List D) (r : List U)
    (L : Domain D X) (R : Domain φ.range Y)
    (v : GeneratorCoset φ.range)

def pullOne (a : Tables.Answer φ.range) : Tables.Answer D :=
  a.map (pullCoset (φ.rangeRestrict.comp f) s (r.map φ.rangeRestrict) L R)

variable (q : U →* G) (hφ : φ.ker ≤ q.ker) (hs : listGroup s = ⊤) (hr : listGroup r = q.ker)

include hs hr in
theorem pullOne_exact (a : Tables.Answer φ.range)
    (ha : (chartRequest f φ s v).Good (chartDenote q φ hφ) a) :
    answers (pullOne f φ s r L R a) =
      (q.comp f) ⁻¹' (chartDenote q φ hφ '' v.solutions) :=
  ChartAnswer.exact f φ s r L R (some v) (fun _ => a) q hφ hs hr
    (by rintro _ he; cases he; exact ha)

end GI.Abelian.Types.ChartAnswer

