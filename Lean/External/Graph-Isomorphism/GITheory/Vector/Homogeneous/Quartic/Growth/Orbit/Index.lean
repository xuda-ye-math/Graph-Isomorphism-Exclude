module

public import GITheory.Vector.Homogeneous.Quartic.Growth.Orbit.Fibers

@[expose] public section

/-!
# A short conjugacy orbit for a cyclic central extension

Record the conjugator modulo the centralizer of the cyclic subgroup
and the conjugate modulo that subgroup. A fixed first coordinate fixes
the appropriate power of the conjugate. In a fixed second coordinate
the remaining ambiguity is at most the number of roots of that power.
-/

namespace GI.Quartic

open Subgroup

variable {K : Type*} [Group K]

private theorem change_conjugator (x g h : K) :
    (g⁻¹*h)⁻¹ * (g⁻¹*x*g) * (g⁻¹*h) = h⁻¹*x*h := by
  simp [mul_assoc]

private theorem fixed_power {x g h : K} {m : ℕ}
    (hc : Commute ((g⁻¹*x*g)^m) (g⁻¹*h)) :
    (g⁻¹*x*g)^m = (h⁻¹*x*h)^m := by
  let b := g⁻¹*h
  calc
    _ = b⁻¹ * (g⁻¹*x*g)^m * b := by
      rw [mul_assoc b⁻¹,show (g⁻¹*x*g)^m * b = b * (g⁻¹*x*g)^m from hc.eq,inv_mul_cancel_left]
    _ = (b⁻¹ * (g⁻¹*x*g) * b)^m := by
      simpa only [inv_inv] using (conj_pow (i := m) (a := b⁻¹) (b := g⁻¹*x*g)).symm
    _ = _ := congrArg (· ^ m) (change_conjugator x g h)

variable [Finite K]

theorem inner_orbit (E : Subgroup K) (x : K) (hx : x ∈ E) :
    Nat.card (Set.range fun k : E => k.val⁻¹*x*k.val) ≤
      (E ⊓ centralizer (E : Set K) : Subgroup K).relIndex E := by
  let Z := (E ⊓ centralizer (E : Set K) : Subgroup K).subgroupOf E
  let f (g : E) := g.val⁻¹*x*g.val
  let r (z : Set.range f) : E := z.property.choose
  apply Nat.card_le_card_of_injective (fun z : Set.range f => (r z : E ⧸ Z))
  intro y z he
  have h : (r y).val⁻¹ * (r z).val ∈ centralizer (E : Set K) :=
    (mem_subgroupOf.mp (QuotientGroup.eq.mp he)).2
  have hy : (r y).val⁻¹ * x * (r y).val ∈ E :=
    E.mul_mem (E.mul_mem (E.inv_mem (r y).property) hx) (r y).property
  apply Subtype.ext
  rw [← show f (r y) = y.val from y.property.choose_spec,
    ← show f (r z) = z.val from z.property.choose_spec]
  have hc : Commute ((r y).val⁻¹ * x * (r y).val) ((r y).val⁻¹ * (r z).val) :=
    mem_centralizer_iff.mp h _ hy
  exact (show f (r y) = f (r z) from by
    unfold f
    rw [← change_conjugator x (r y).val (r z).val,mul_assoc _ _ ((r y).val⁻¹ * (r z).val),
      hc.eq,inv_mul_cancel_left])

theorem cyclic_central_orbit (A E : Subgroup K) [A.Normal] [E.Normal] [IsCyclic A]
    (hc : A ≤ centralizer (E : Set K)) (x : K) (hx : x ∈ E) :
    Nat.card (Set.range fun k : K => k⁻¹*x*k) ≤
      (centralizer (A : Set K)).index * A.relIndex E * A.relIndex E := by
  let C := centralizer (A : Set K)
  let f (k : K) := k⁻¹*x*k
  have hf (k : K) : f k ∈ E := by
    simpa only [inv_inv] using ((show E.Normal from inferInstance).conj_mem x hx k⁻¹)
  let z (k : K) : E := ⟨f k,hf k⟩
  let tag (k : K) : (K ⧸ C) × (E ⧸ A.subgroupOf E) := (k,z k)
  have hn : 0 < A.relIndex E := Nat.card_pos (α := E ⧸ A.subgroupOf E)
  have agree (g h : K) (he : tag g = tag h) :
      (f g)⁻¹ * f h ∈ A ∧ ((f g)⁻¹ * f h) ^ A.relIndex E = 1 := by
    have hC : g⁻¹*h ∈ C := QuotientGroup.eq.mp (congrArg Prod.fst he)
    have hA : (f g)⁻¹ * f h ∈ A :=
      mem_subgroupOf.mp (QuotientGroup.eq.mp (congrArg Prod.snd he))
    refine ⟨hA,Growth.same_power hc (hf g) hA ?_⟩
    exact fixed_power (x := x) (g := g) (h := h)
      (mem_centralizer_iff.mp hC _ (A.pow_relIndex_mem (hf g)))
  apply (Growth.tagged_range A f tag hn agree).trans
  rw [Nat.card_prod]
  exact le_rfl

theorem growth_orbit {u : ℕ} (A E : Subgroup K) [A.Normal] [E.Normal] [IsCyclic A]
    (_hle : A ≤ E) (hc : A ≤ centralizer (E : Set K)) (_hz : E ⊓ centralizer (E : Set K) ≤ A)
    (h1 : (centralizer (A : Set K)).index ≤ u) (h2 : A.relIndex E ≤ u^2)
    (x : K) (hx : x ∈ E) : Nat.card (Set.range fun k : K => k⁻¹*x*k) ≤ u^5 := by
  refine (cyclic_central_orbit A E hc x hx).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2).trans_eq ?_)
  rw [← pow_succ',← pow_add]

end GI.Quartic
