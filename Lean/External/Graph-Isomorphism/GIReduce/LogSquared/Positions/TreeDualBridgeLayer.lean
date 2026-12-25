module

public import GIReduce.LogSquared.Positions.TreeDualImageLayer

@[expose] public section

/-! # Moving a central-by-primary kernel to the common product before descent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Function Subgroup
open scoped _root_.Classical
variable {G H Q X : Type} [Group G] [Group H] [Group Q] [Group X]
    {p M : ℕ} (f : G →* H) (δ : G →* Q) (η : X →* H)

def companion : bridge f η →* Q × X :=
  (δ.comp (back f η)).prod (forward f η)

theorem pointed {x : bridge f η} (hx : x ∈ (forward f η).ker) : back f η x ∈ f.ker :=
  MonoidHom.mem_ker.mpr (by rw [bridge_agree,MonoidHom.mem_ker.mp hx,map_one])

theorem ImageLayer.lifted [Finite G] (h : ImageLayer f δ p M) :
    ImageLayer (forward f η) (companion f δ η) p M := by
  have y {x : bridge f η} (u : x ∈ (companion f δ η).ker) :
      forward f η x = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp u)
  constructor
  · let π := ((back f η).comp (companion f δ η).ker.subtype).codRestrict δ.ker
      (fun x => MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp x.property)))
    exact h.primary.of_injective π fun a b e => Subtype.ext (Subtype.ext
      (Prod.ext (congrArg Subtype.val e) ((y a.property).trans (y b.property).symm)))
  · exact fun _ hx => MonoidHom.mem_ker.mpr (y hx)
  · intro x hx z
    refine Prod.ext (h.central _ (pointed f η hx) (back f η z)) ?_
    change forward f η z * forward f η x = forward f η x * forward f η z
    rw [MonoidHom.mem_ker.mp hx,mul_one,one_mul]
  · let A := (forward f η).ker.map (companion f δ η)
    have v (a : A) : a.val.1 ∈ f.ker.map δ ∧ a.val.2 = 1 := by
      obtain ⟨x,hx,e⟩ := a.property
      rw [← e]
      exact ⟨⟨_,pointed f η hx,rfl⟩,MonoidHom.mem_ker.mp hx⟩
    let _ := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
    let u : A → f.ker.map δ := fun a => ⟨_,(v a).1⟩
    refine (Nat.card_le_card_of_injective u ?_).trans h.mass
    exact fun a b e => Subtype.ext (Prod.ext (congrArg Subtype.val e)
      ((v a).2.trans (v b).2.symm))

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
