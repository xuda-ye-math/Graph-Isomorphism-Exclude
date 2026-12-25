module

public import GITheory.Group.Height.Proper.RootBound
public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# Bounded generation for the diagram-field twists

For the fixed fields of size two and three use the order estimate
directly. For larger fixed fields the detected root is available
on the intermediate cover. This avoids doubling the exponent for
all field sizes.
-/

namespace GI

namespace Geck

variable {I M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing I ℤ M N}
  {b : P.Base} [Fintype I] [P.IsReduced]

theorem TwistedType.dimension_bound {e : ℕ} (h : TwistedType b e) :
    e*(b.support.card + Nat.card I)^2 ≤ 12168 := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [h.rank]
    exact (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left (h.card Code.d4) _) _)).trans (by decide)
  · rw [h.rank]
    exact (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left (h.card Code.e6) _) _)).trans (by decide)

end Geck

namespace Simple

universe u v

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

theorem BoundedRoot.generators_sharp {b : ℕ} (h : BoundedRoot.{u,v} T b) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ 3 * xs.length ≤ 6+5*b := by
  rcases h with hs|⟨F,_,_,ht,hf⟩
  · obtain ⟨xs,hg,hb⟩ := log_generators hs
    exact ⟨xs,hg,by omega⟩
  obtain ⟨s⟩ := Height.Proper.Seed.exists_seed hf
  exact s.generators_sharp ht

private theorem small_field_order {q n b : ℕ} (k : ℕ) (hq : q < 4)
    (hn : n ≤ 3*k) (hb : 5*k ≤ b) : q ^ n ≤ 2 ^ b := by
  have h : 3 ^ (3*k) ≤ 2 ^ (5*k) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_left (show q ≤ 3 by omega) n).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans
      (h.trans (Nat.pow_le_pow_right (by decide) hb)))

theorem DiagramExceptional.generators (h : DiagramExceptional.{u,v} T) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length ≤ 20282 := by
  obtain ⟨I,M,N,_,_,_,P,_,b,D,p,_,m,e,hm,hb,K,hK,q,hq,hk⟩ := h
  have he : 0 < e := by rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  obtain ⟨δ,hδ,ht⟩ := Geck.subfield p hm he
  by_cases hf : Nat.card (GaloisField p m) < 4
  · let E := GaloisField p (m*e)
    let f := (Geck.group b E).subtype.comp (D.standard p m e).subtype
    have hi := (Geck.group b E).subtype_injective.comp (D.standard p m e).subtype_injective
    have ho := Chevalley.order_of_cover (f.comp K.subtype) (hi.comp K.subtype_injective)
      q hq (Geck.dimension b E).le ht.le
    obtain ⟨xs,hg,hl⟩ := log_generators (ho.trans (small_field_order (b := 20280) 4056 hf hb.dimension_bound (by decide)))
    exact ⟨xs,hg,by omega⟩
  obtain ⟨i,hi,hd⟩ := D.fixed_vertex hb.vertex.1 hb.vertex.2
  have hr := D.intermediate _ δ hδ hi hd ht.le hK q hq hk hb.dimension_bound
    (fun h' => (hf h').elim)
  obtain ⟨xs,hg,hl⟩ := hr.generators_sharp
  exact ⟨xs,hg,by omega⟩

end Simple
end GI
