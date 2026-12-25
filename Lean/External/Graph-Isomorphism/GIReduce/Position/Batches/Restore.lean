module

public import GIReduce.Position.Batches.Transversal
public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-!
# Restoring the normal subgroup and merging exact branches

Every member of the normal subgroup fixes the source. A successful
branch can therefore adjoin all its generators on the left. A transversal
of the product with the transport subgroup supplies the right tails.
Ternary closure is proved for the full union before merging.
-/

namespace GI.Position.Batches

open GI.FiniteAlgebra.Transport

variable {S H G Y : Type*} [Group S] [Group H] [Group G]

def bringBack (ks : List S) (f : H →* S) (r : S) (a : Option (GeneratorCoset H)) :
    Option (GeneratorCoset S) :=
  a.map fun b => ⟨ks ++ b.generators.map f, f b.rep * r⟩

theorem bringBack_iff (K : Subgroup S) [K.Normal] (ks : List S) (hk : listGroup ks = K)
    (f : H →* S) (r : S) (a : Option (GeneratorCoset H)) (g : S) :
    g ∈ answers (bringBack ks f r a) ↔ ∃ k ∈ K, ∃ h ∈ answers a, k * (f h * r) = g := by
  cases a with
  | none =>
    exact iff_of_false (fun h => h) (fun ⟨_,_,_,h,_⟩ => h)
  | some b =>
    change g ∈ RightSet (listGroup (ks ++ b.generators.map f)) (f b.rep * r) ↔ _
    rw [mem_rightSet, listGroup_append, listGroup_map, hk, Subgroup.mem_sup_of_normal_left]
    constructor
    · rintro ⟨k,hk,_,⟨v,hv,rfl⟩,he⟩
      refine ⟨k,hk,v*b.rep,(mul_mem_rightSet _ _ _).mpr hv,?_⟩
      rw [map_mul, mul_assoc (f v), ← mul_assoc, he, inv_mul_cancel_right]
    · rintro ⟨k,hk,h,hh,rfl⟩
      refine ⟨k,hk,f (h*b.rep⁻¹),Subgroup.mem_map_of_mem f hh,?_⟩
      simp [mul_assoc]

def restore (ks : List S) (T : Subgroup S) (rs : List S)
    (solve : S → Option (GeneratorCoset T)) : Option (GeneratorCoset S) :=
  GeneratorCoset.merge (rs.map fun r => bringBack ks T.subtype r (solve r))

theorem restored_union (ρ : RightAction S Y) (x y : Y) (K T : Subgroup S) [K.Normal]
    (ks rs : List S) (solve : S → Option (GeneratorCoset T))
    (hk : listGroup ks = K) (hfix : K ≤ ρ.stabilizer x) (hr : Covers (K ⊔ T) rs)
    (hs : ∀ r ∈ rs, answers (solve r) = {h | ρ.act x (h.val * r) = y}) :
    (⋃ a ∈ rs.map (fun r => bringBack ks T.subtype r (solve r)), answers a) =
      {g | ρ.act x g = y} := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨_,ha,hg⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,hk',h,hh,rfl⟩ := (bringBack_iff K ks hk _ _ _ _).mp hg
    rw [hs r hr] at hh
    change ρ.act x (k * (h.val * r)) = y
    rw [ρ.act_mul, show ρ.act x k = x from hfix hk']
    exact hh
  · intro hg
    obtain ⟨r,hr,hle⟩ := hr g
    obtain ⟨k,hk',v,hv,he⟩ := Subgroup.mem_sup_of_normal_left.mp hle
    have he' : k * (v*r) = g := by rw [← mul_assoc, he, inv_mul_cancel_right]
    refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,(bringBack_iff K ks hk _ _ _ _).mpr
      ⟨k,hk',⟨v,hv⟩,?_,he'⟩⟩
    rw [hs r hr]
    change ρ.act x g = y at hg
    rw [← he', ρ.act_mul, show ρ.act x k = x from hfix hk'] at hg
    exact hg

theorem restore_correct (ρ : RightAction S Y) (x y : Y) (K T : Subgroup S) [K.Normal]
    (ks rs : List S) (solve : S → Option (GeneratorCoset T))
    (hk : listGroup ks = K) (hfix : K ≤ ρ.stabilizer x) (hr : Covers (K ⊔ T) rs)
    (hs : ∀ r ∈ rs, answers (solve r) = {h | ρ.act x (h.val * r) = y}) :
    answers (restore ks T rs solve) = {g | ρ.act x g = y} := by
  have he := restored_union ρ x y K T ks rs solve hk hfix hr hs
  refine (GeneratorCoset.merge_correct _ ?_).trans he
  unfold answers at he
  rw [he]
  intro g h k hg hh hk
  change ρ.act x g = y at hg
  change ρ.act x h = y at hh
  change ρ.act x (g*h⁻¹*k) = y
  rw [ρ.act_mul, ρ.act_mul, hg, ← hh, ρ.act_inv, hh]
  exact hk

def finish (p : S →* G) (z : G) (a : Option (GeneratorCoset S)) :
    Option (GeneratorCoset G) :=
  a.map fun b => ⟨b.generators.map p, p b.rep * z⟩

theorem finish_iff (p : S →* G) (z : G) (a : Option (GeneratorCoset S)) (g : G) :
    g ∈ answers (finish p z a) ↔ ∃ s ∈ answers a, p s * z = g := by
  cases a with
  | none => exact iff_of_false (fun h => h) (fun ⟨_,h,_⟩ => h)
  | some b =>
    change g ∈ RightSet (listGroup (b.generators.map p)) (p b.rep * z) ↔ _
    rw [mem_rightSet, listGroup_map, Subgroup.mem_map]
    constructor
    · rintro ⟨x,hx,he⟩
      refine ⟨x*b.rep,(mul_mem_rightSet _ _ _).mpr hx,?_⟩
      rw [map_mul, mul_assoc, he, inv_mul_cancel_right]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x*b.rep⁻¹,hx,by simp [mul_assoc]⟩

theorem finish_correct (ρ : RightAction G Y) (x y : Y) (p : S →* G) (z : G)
    (a : Option (GeneratorCoset S))
    (ha : answers a = {s | (ρ.comap p).act x s = ρ.act y z⁻¹}) :
    answers (finish p z a) = RightSet p.range z ∩ {g | ρ.act x g = y} := by
  ext g
  rw [finish_iff, ha, Set.mem_inter_iff, mem_rightSet, MonoidHom.mem_range]
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨⟨s,by rw [mul_inv_cancel_right]⟩,?_⟩
    change ρ.act x (p s * z) = y
    rw [ρ.act_mul, show ρ.act x (p s) = ρ.act y z⁻¹ from hs, ρ.inv_act]
  · rintro ⟨⟨s,hs⟩,hg⟩
    refine ⟨s,?_,by rw [hs,inv_mul_cancel_right]⟩
    change ρ.act x (p s) = ρ.act y z⁻¹
    rw [hs, ρ.act_mul, show ρ.act x g = y from hg]

end GI.Position.Batches
