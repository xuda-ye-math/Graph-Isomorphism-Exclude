module

public import GIReduce.Abelian.Preliminary.Quartic.Match.First
public import GIReduce.Abelian.Preliminary.Quartic.Match.Numbered

@[expose] public section

/-!
# The source presented by the masked generators

The measured action has precisely the kernel of the abstract joint
quotient. Transferring equality of images also identifies the top
of the actual masked input.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open Subgroup GI.Faithful

private theorem factor_image {G P V : Type} [Group G] [Group P] [Group V]
    {A B : Subgroup G} {f : G →* P} {g : G →* V}
    (hk : f.ker ≤ g.ker) (he : A.map f = B.map f) : A.map g = B.map g := by
  have aux {U W : Subgroup G} (h : U.map f ≤ W.map f) : U.map g ≤ W.map g := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := h (mem_map_of_mem f hx)
    exact ⟨y,hy,(quotient_agree g y x).mpr (hk ((quotient_agree f y x).mp hyx))⟩
  exact le_antisymm (aux he.le) (aux he.ge)

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    [∀ i, (E i).Normal] [(product π e E).Normal]
    {k w n : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    {C : Cover.Chart H Q I n} {q : H →* G} (hc : C.Valid q π e)
    (r : Request H) (M : Lifts C.top r.left) (m : Moves π e) (ha : ∀ i, Heavy.Accept (E i))

include hc ha

theorem Motion.denominator :
    listGroup (C.computed.action C) = (D.image.comp q).ker := by
  rw [hc.computed_correct.action_eq hc E ha,← D.kernel]
  rfl

theorem Motion.masked :
    (side q (C.matchedInput r M)).map D.image =
    (Direct.expansion π e (r.left.map q) E m ha).map D.image := by
  apply factor_image D.kernel.symm.le
  let S := C.matchedInput r M
  let F := joint π e E
  let A := Direct.expansion π e (r.left.map q) E m ha
  have hs : S.solutions = (listGroup S.generators : Set H) := by
    ext x
    rw [GeneratorCoset.solutions,mem_rightSet,show S.rep = 1 from rfl,inv_one,mul_one]
    rfl
  have h : (F.comp q) '' S.solutions = (F.comp q) '' (q ⁻¹' (A : Set G)) :=
    Cover.input_exact r C.top M C.clip _ C.view C.rows q π e hc.top hc.clip E m ha
      hc.onto C.complete (hc.computed_correct.action_eq hc E ha)
  have hi : F '' (q '' S.solutions) = F '' (q '' (q ⁻¹' (A : Set G))) := by
    rw [Set.image_image,Set.image_image]
    exact h
  rw [hs,Set.image_preimage_eq _ hc.onto] at hi
  exact SetLike.coe_injective hi

include D m in
theorem Motion.top {B : Subgroup G} (ht : (r.left.map q).map π = B.map π) :
    (side q (C.matchedInput r M)).map π = B.map π := by
  have hk : D.image.ker ≤ π.ker := fun _ h => congrArg Prod.fst (MonoidHom.mem_ker.mp h)
  rw [factor_image hk (D.masked hc r M m ha),Direct.expansion_top,ht]

end GI.Abelian.Preliminary.Match
