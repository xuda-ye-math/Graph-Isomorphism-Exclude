module

public import GITheory.Auxiliary.SingleExponential.Forest.Tiles

@[expose] public section

/-!
# Recovering aligned labels by stabilizer comparisons

A child stabilizer determines its top kernel by intersection of its
conjugates. In a large alternating action different children have
different stabilizers. Thus comparing two child stabilizers recovers
both the top class and its unique alignment, without listing any
bijections.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u v : T.tops H)

def Paired (H : Subgroup (Perm X)) (a b : Finset X) :=
  ∀ g ∈ H, regions X g a = a ↔ regions X g b = b

theorem fixed_iff (g : H) (i : T.children u.val) :
    (R.project u g).val i = i ↔ regions X g.val i.val = i.val :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem core (i : T.children u.val) (g : H) :
    g ∈ (R.project u).ker ↔ ∀ k : H, regions X (k⁻¹ * g * k).val i.val = i.val := by
  rw [show (∀ k : H, regions X (k⁻¹ * g * k).val i.val = i.val) ↔
    ∀ k : H, (R.project u (k⁻¹ * g * k)).val i = i from
      forall_congr' fun k => (R.fixed_iff u (k⁻¹ * g * k) i).symm]
  simp only [MonoidHom.mem_ker,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,
    Perm.mul_apply,Perm.inv_def,symm_apply_eq]
  constructor
  · intro h k
    rw [h,Subgroup.coe_one,Perm.one_apply]
  intro h
  apply Subtype.ext
  ext j : 1
  have := R.many u
  obtain ⟨a,rfl⟩ := alternating_transitive (by omega : 4 ≤ Nat.card (T.children u.val)) i j
  obtain ⟨k,rfl⟩ := R.project_onto u a
  exact h k

theorem kernels {i : T.children u.val} {j : T.children v.val} (h : Paired H i.val j.val) :
    (R.project u).ker = (R.project v).ker := by
  ext g
  rw [R.core u i,R.core v j]
  exact forall_congr' fun k => h _ (k⁻¹ * g * k).property

theorem partner (b : R.members u) (i : T.children u.val) :
    Paired H i.val (R.labels u b i).val := by
  intro g hg
  rw [← R.fixed_iff u ⟨g,hg⟩ i,R.aligned u b ⟨g,hg⟩]
  exact ⟨fun h => by rw [h],fun h => (R.labels u b).injective (Subtype.ext h)⟩

theorem unique (b : R.members u) (i : T.children u.val) (j : T.children b.val) :
    Paired H i.val j.val ↔ R.labels u b i = j := by
  refine ⟨fun h => ?_,fun he => he ▸ R.partner u b i⟩
  by_contra hn
  have := R.many (R.asTop u b)
  obtain ⟨p,_,hp,hj⟩ := Alternating.separates
    (show 4 ≤ Nat.card (T.children (R.asTop u b).val) by omega) hn
  obtain ⟨g,rfl⟩ := R.project_onto (R.asTop u b) p
  have hh := (R.fixed_iff (R.asTop u b) g (R.labels u b i)).mp hp
  exact hj ((R.fixed_iff (R.asTop u b) g j).mpr
    ((h _ g.property).mp ((R.partner u b i _ g.property).mpr hh)))

theorem same :
    v.val ∈ R.members u ↔ ∃ a ∈ T.children u.val, ∃ b ∈ T.children v.val, Paired H a b := by
  constructor
  · intro hv
    have := (R.large u).1
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (T.children u.val).card by omega)
    let i : T.children u.val := ⟨a,ha⟩
    let w : R.members u := ⟨v.val,hv⟩
    exact ⟨a,ha,_,(R.labels u w i).property,R.partner u w i⟩
  rintro ⟨a,ha,b,hb,h⟩
  exact (R.member u v).mpr (R.kernels u v (i := ⟨a,ha⟩) (j := ⟨b,hb⟩) h)

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
