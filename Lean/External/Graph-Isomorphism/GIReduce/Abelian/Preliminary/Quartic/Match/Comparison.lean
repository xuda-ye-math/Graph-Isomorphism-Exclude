module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Panel

@[expose] public section

/-!
# Comparing the two projected cosets

The common top is retained by the equal-top subgroup. With a shift
in the top kernel, comparison of all the marks is precisely equality
of the two shifted joint images.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match.Motion

open Subgroup Function GI.Faithful GI.Faithful.Linked

variable {G Q I : Type} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    {k w : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    {A B : Subgroup G} {X : Subgroup Q} (hA : A.map π = X) (hB : B.map π = X)

def readLeft : (D.panel hA).Pairs (D.panel hB) →* Q × Perm (k*w) :=
  (A.map D.image).subtype.comp ((D.panel hA).left (D.panel hB))

theorem comparison {z : G} (hz : π z = 1) :
    D.readLeft hA hB '' ((D.panel hA).twin (D.panel hB)).equalizer 1 (D.marks z)⁻¹ =
      (↑(A.map D.image) : Set _) ∩ RightSet (B.map D.image) (D.image z) := by
  have h := (D.panel hA).equalizer (D.panel hB) 1 (D.marks z)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  rw [inv_one] at h
  rw [h]
  ext p
  constructor
  · rintro ⟨⟨⟨a,b⟩,he⟩,hm,rfl⟩
    refine ⟨a.property,?_⟩
    change a.val.2 * 1 = b.val.2 * D.marks z at hm
    rw [mul_one] at hm
    have ht : a.val.1 = b.val.1 := congrArg Subtype.val he
    have h' : a.val = b.val * D.image z :=
      Prod.ext (ht.trans (by change _ = b.val.1 * π z; rw [hz,mul_one])) hm
    change a.val * (D.image z)⁻¹ ∈ B.map D.image
    rw [h',mul_inv_cancel_right]
    exact b.property
  rintro ⟨ha,hb⟩
  let a : A.map D.image := ⟨p,ha⟩
  let b : B.map D.image := ⟨p*(D.image z)⁻¹,hb⟩
  have ht : (D.panel hA).top a = (D.panel hB).top b := by
    apply Subtype.ext
    change p.1 = p.1 * (π z)⁻¹
    rw [hz,inv_one,mul_one]
  refine ⟨⟨(a,b),ht⟩,?_,rfl⟩
  change p.2 * 1 = p.2 * (D.marks z)⁻¹ * D.marks z
  rw [inv_mul_cancel_right,mul_one]

theorem projected {H : Type} [Group H] (q : H →* G) (S T : GeneratorCoset H)
    (hs : S.rep = 1) (hz : π (q T.rep) = 1)
    (hS : ((listGroup S.generators).map q).map π = X)
    (hT : ((listGroup T.generators).map q).map π = X) :
    D.readLeft hS hT '' ((D.panel hS).twin (D.panel hT)).equalizer 1 (D.marks (q T.rep))⁻¹ =
      (D.image.comp q) '' S.solutions ∩ (D.image.comp q) '' T.solutions := by
  rw [D.comparison hS hT hz,GeneratorCoset.solutions,GeneratorCoset.solutions,
    project_coset,project_coset,hs,map_one,map_map,map_map]
  ext a
  rw [Set.mem_inter_iff,Set.mem_inter_iff,mem_rightSet (u := (1 : Q × Perm (k*w))),inv_one,mul_one]
  rfl

end GI.Abelian.Preliminary.Match.Motion
