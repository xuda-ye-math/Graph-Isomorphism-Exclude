module

public import GIReduce.Abelian.Types.ChartAnswer
public import GIReduce.Abelian.Types.Intersection
public import GIReduce.Abelian.Types.Chart
public import GITheory.Abelian.Types.Preliminary

@[expose] public section

/-!
# The denoted preliminary call

Use the actual image of the synchronized generators on the copied
chart. The denoted right side is the whole independent transporter.
The left side retains the original simultaneous lifts.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

variable (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V)

variable [Finite V] [Fintype (Index ρ H)] [DecidableEq (Index ρ H)]
    (rows : List (Index ρ H)) (t : Option (GeneratorCoset Q))

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable (C : p.Chart ρ)

abbrev values := L.allowed ρ M rows t C.map.rangeRestrict

variable (h : Exact ρ M x y) (hr : ∀ a, a ∈ rows)
    (ht : answers t = p.top ρ '' p.seek ρ x y)

include h hr ht in
theorem values_eq :
    chartDenote (p.denote ρ) C.map C.kernel '' answers (L.values ρ M rows t C) =
      p.seek ρ x y := by
  rw [answers,values,L.allowed_eq ρ M x y rows t C.map.rangeRestrict h hr ht,
    Projection.second,Set.image_image]
  have he := funext (chartDenote_apply (p.denote ρ) C.map C.kernel)
  rw [he]
  change p.denote ρ '' (p.denote ρ ⁻¹' (p.seek ρ x y)) = _
  exact Set.image_preimage_eq _ (p.denote_onto ρ)

variable (s : List G) (hs : listGroup s = ⊤)

include h hr ht hs in
theorem request_input (z : GeneratorCoset C.map.range)
    (hz : L.values ρ M rows t C = some z) :
    let q := chartDenote (p.denote ρ) C.map C.kernel
    let a := chartRequest (p.together ρ) C.map s z
    Covers (p.top ρ) (p.kernelProduct ρ) (a.left.map q) ∧
      Independent (p.top ρ) (p.kernelProduct ρ) (a.right.map q) ∧
      a.left.map ((p.top ρ).comp q) = ⊤ := by
  have he := L.values_eq ρ M x y rows t C h hr ht
  rw [hz] at he
  change chartDenote (p.denote ρ) C.map C.kernel '' z.solutions = _ at he
  have hw := he.le ⟨z.rep,mem_rightSet_self _ _,rfl⟩
  rw [← p.source_coset ρ hw,GeneratorCoset.solutions,project_coset] at he
  dsimp only
  have hl := chartRequest_left (p.together ρ) C.map s z (p.denote ρ) C.kernel hs
  rw [hl,← Subgroup.map_map,hl]
  refine ⟨p.first_covers ρ,?_,?_⟩
  · change Independent _ _ ((listGroup z.generators).map _)
    rw [((rightSet_eq_iff _ _ _ _).mp he).1]
    exact p.independent ρ x
  · apply top_unique
    intro q _
    exact ⟨_,⟨p.lift q,rfl⟩,p.right_inv q⟩

variable {X : Type*} [Fintype X] [DecidableEq X]
    (r : List (p.synchronized ρ)) (hk : listGroup r = (p.denote ρ).ker)
    (U : GI.Service.Domain G X) (A : ∀ a : Request C.map.range, a.Reply)

def applyRequest := ChartAnswer.lift (p.together ρ) C.map s r U
  (chartDomain C.map.range) (L.values ρ M rows t C) A

include h hr ht hs hk in
theorem request_eq (hA : ∀ z, L.values ρ M rows t C = some z →
    (chartRequest (p.together ρ) C.map s z).Good (chartDenote (p.denote ρ) C.map C.kernel)
      (A (chartRequest (p.together ρ) C.map s z))) :
    answers (L.applyRequest ρ M rows t C s r U A) = {g | ρ.act g x = y} := by
  rw [applyRequest,ChartAnswer.exact (p.together ρ) C.map s r U
    (chartDomain C.map.range) _ A (p.denote ρ) C.kernel hs hk hA,
    L.values_eq ρ M x y rows t C h hr ht]
  ext g
  exact iff_of_eq (congrArg (fun u => u ∈ p.seek ρ x y) (p.denote_together ρ g))

end GI.Abelian.Types.Projection.Recovery
