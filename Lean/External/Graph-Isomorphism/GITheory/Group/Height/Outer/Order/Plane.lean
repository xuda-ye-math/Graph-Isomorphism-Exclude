module

public import GITheory.Group.Height.Outer.Order.Count
public import GITheory.Group.Height.Outer.PSU.RankAction.Derived

@[expose] public section

/-!
# Cost of fixing the hyperbolic plane pointwise

The ordered pair acts on the rank-one subgroup through the opposite
pair in the projective linear group. Its action is determined by one
field automorphism and a single root coefficient. Fixing this action
fixes the exchange, the central root and the split torus.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Simple GI.Hermitian

private theorem rank_index {k G : Type*} [Field k] [Finite k] [Group G]
    (f : G →* RankTwo.pair k) : f.ker.index ≤ (Nat.card k)^2 := by
  obtain ⟨z,hz⟩ := OuterOrder.field_generator k
  rw [pow_two,← Nat.card_prod]
  apply OuterOrder.index_labels f.ker
    (fun a => (RankTwo.first (f a) 1,RankTwo.normalized (f a) z))
  intro a b he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have h : RankTwo.normalized (f a) = RankTwo.normalized (f b) := hz h₂
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  apply RankTwo.first_ext
  intro x
  rw [RankTwo.first_normalized (f a) x,RankTwo.first_normalized (f b) x,h,h₁]

private theorem root_map {T k : Type*} [Group T] (r : k → T) (R : Subgroup T)
    (h : ∀ u, u ∈ R ↔ ∃ x, r x = u) (a : MulAut T)
    (ha : R.map a.toMonoidHom = R) (x : k) : ∃ y, a (r x) = r y := by
  have hm : a (r x) ∈ R.map a.toMonoidHom := ⟨_,(h _).mpr ⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := (h _).mp (ha ▸ hm)
  exact ⟨y,hy.symm⟩

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) {δ : F} (hd : δ ≠ 0) (hs : star δ = -δ)

def PlaneFixed (a : MulAut T) : Prop :=
  (∀ z h, a (q (shift 0 z h)) = q (shift 0 z h)) ∧
  a (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) ∧
  ∀ t ht hts, a (q (torus ι t ht hts)) = q (torus ι t ht hts)

open RankAction in
theorem plane_kernel [Finite F] (hk : q.ker ≤ Subgroup.center (SU ι F)) :
    ∃ U : Subgroup (pair q δ hd hs), U.index ≤ (Nat.card F)^2 ∧
      ∀ a ∈ U, PlaneFixed q hd hs a.val := by
  have h := coefficient_action (image q δ hd hs) (central_kernel q δ hd hs hk)
    (pair q δ hd hs)
    (fun a => root_map _ _ (opposite_iff q δ hd hs) a.val
      ((mem_pair q δ hd hs _).mp a.property).2)
    (fun a => root_map _ _ (root_iff q δ hd hs) a.val
      ((mem_pair q δ hd hs _).mp a.property).1)
  obtain ⟨f,hf⟩ := h
  have hc : Nat.card (fixed F) ≤ Nat.card F :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ fixed F))
  refine ⟨f.ker,(rank_index f).trans (Nat.pow_le_pow_left hc _),?_⟩
  intro a ha
  have he := MonoidHom.mem_ker.mp ha
  have fix (u : T) (hu : u ∈ (image q δ hd hs).range) : a.val u = u := by
    obtain ⟨g,rfl⟩ := hu
    apply root_induction (fun b => a.val (image q δ hd hs b) = image q δ hd hs b) _ _ _ g
    · intro x
      have hx := RankTwo.on_upper (f a) x
      rw [he] at hx
      rw [(hf a x).1,he,← RankTwo.upper_injective hx]
    · intro x
      have hx := RankTwo.on_lower (f a) x
      rw [he] at hx
      rw [(hf a x).2,he,← RankTwo.lower_injective hx]
    intro b c hb hc
    rw [map_mul,map_mul,hb,hc]
  refine ⟨?_,fix _ (weyl_mem q δ hd hs),fun t ht hts =>
    fix _ (torus_mem q δ hd hs t ht hts)⟩
  intro z h
  obtain ⟨x,hx⟩ := (root_iff q δ hd hs _).mp ⟨z,h,rfl⟩
  exact fix _ ⟨_,hx⟩

end GI.Height.OuterBudget.Unitary
