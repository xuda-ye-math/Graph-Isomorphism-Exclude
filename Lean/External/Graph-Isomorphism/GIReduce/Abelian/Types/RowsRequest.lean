module

public import GIReduce.Abelian.Types.ChartAnswer
public import GIReduce.Abelian.Types.RowsAnswer
public import GITheory.Abelian.Types.RowsDirect

@[expose] public section

/-!
# The direct preliminary request for arbitrary compatible rows

A successful synchronized transporter supplies the right chart coset.
The image of its source is independent across kernel coordinates.
The left source covers every coordinate and surjects onto the full top.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

variable (L : p.Recovery) (M : I → I → Option (GeneratorCoset G))

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport GI.Service

variable [H.Normal] {K : I → Type*} [∀ i, Group (K i)] (D : S.Factors K)
    [DecidableEq I] (rows : List I) (t : Option (GeneratorCoset Q))
    {P : Type*} [Group P] (φ : S.group →* P) (hφ : φ.ker ≤ D.denote.ker)
    (h : S.Exact M) (hr : ∀ i, i ∈ rows)
    (ht : (GeneratorCoset.interpret t).solutions = Matches S.action S.projected)

include h hr ht in
theorem denoted :
    chartDenote D.denote φ hφ '' answers (S.allowed L M rows t φ.rangeRestrict) =
      D.denote '' S.solutions := by
  rw [answers,S.allowed_eq L M rows t h hr ht φ.rangeRestrict,Set.image_image]
  exact congrArg (fun f => f '' S.solutions) (funext (chartDenote_apply D.denote φ hφ))

variable (s : List G) (hs : listGroup s = ⊤)

include h hr ht hs in
theorem request_input (z : GeneratorCoset φ.range)
    (hz : S.allowed L M rows t φ.rangeRestrict = some z) :
    let q := chartDenote D.denote φ hφ
    let a := chartRequest S.together φ s z
    Covers D.top D.product (a.left.map q) ∧ Independent D.top D.product (a.right.map q) ∧
    a.left.map (D.top.comp q) = ⊤ := by
  have he := S.denoted L M D rows t φ hφ h hr ht
  rw [hz] at he
  change chartDenote D.denote φ hφ '' z.solutions = _ at he
  obtain ⟨w,hw,_⟩ := he.le ⟨z.rep,mem_rightSet_self _ _,rfl⟩
  rw [← D.projected_coset hw,GeneratorCoset.solutions,project_coset] at he
  dsimp only
  have hl := chartRequest_left S.together φ s z D.denote hφ hs
  rw [hl,← Subgroup.map_map,hl]
  refine ⟨D.covers,?_,?_⟩
  · change Independent _ _ ((listGroup z.generators).map _)
    rw [((rightSet_eq_iff _ _ _ _).mp he).1]
    exact D.independent hw
  · apply top_unique
    intro q _
    exact ⟨_,⟨p.lift q,rfl⟩,p.right_inv q⟩

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (r : List S.group) (hk : listGroup r = D.denote.ker)
    (U : Domain G X) (R : Domain φ.range Y) (A : ∀ a : Request φ.range, a.Reply)

include h hr ht hs hk in
theorem request_eq (hA : ∀ z, S.allowed L M rows t φ.rangeRestrict = some z →
    (chartRequest S.together φ s z).Good (chartDenote D.denote φ hφ)
      (A (chartRequest S.together φ s z))) :
    answers (ChartAnswer.lift S.together φ s r U R (S.allowed L M rows t φ.rangeRestrict) A) =
      Matches (S.action.comap p.π) S.table := by
  rw [ChartAnswer.exact S.together φ s r U R _ A D.denote hφ hs hk hA,
    S.denoted L M D rows t φ hφ h hr ht]
  exact S.through D.denote fun _ hw => D.denote_kernel.le.trans (D.silent_source hw)

end GI.Abelian.Types.Projection.Rows
