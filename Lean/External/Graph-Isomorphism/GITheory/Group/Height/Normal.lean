module

public import GITheory.Group.Height.Residual

@[expose] public section

/-!
# Adding heights in a normal extension

The residuals of the normal subgroup are characteristic in it and
hence normal in the whole group. Strong induction on the height of
the normal subgroup applies both above the lifted witness and above
the smaller residuals that pay for individual actions.
-/

namespace GI.Height

open Subgroup

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {a b : ℕ}

namespace residual

abbrev lifted (j : ℕ) (N : Subgroup G) := (residual j N).map N.subtype

theorem lifted_le (j : ℕ) (N : Subgroup G) : lifted j N ≤ N := map_subtype_le _

theorem interval (j : ℕ) (N : Subgroup G) [N.Normal] :
    At j (N.map (QuotientGroup.mk' (lifted j N))) := by
  let p := (QuotientGroup.mk' (lifted j N)).subgroupMap N
  have he : residual j N = p.ker := by
    ext x
    have hx : x ∈ p.ker ↔ x.val ∈ lifted j N := by
      rw [MonoidHom.mem_ker,← QuotientGroup.eq_one_iff x.val]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [hx]
    exact (mem_map_iff_mem N.subtype_injective).symm
  exact (quotient j N).equiv ((QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective p
      ((QuotientGroup.mk' (lifted j N)).subgroupMap_surjective N)))

end residual

theorem At.extension (N : Subgroup G) [N.Normal] (hn : At b N) (hq : At a (G ⧸ N)) :
    At (b+a) G := by
  induction b using Nat.strong_induction_on generalizing G with
  | ind b ih =>
    cases b with
    | zero =>
      have := (At.zero _).mp hn
      have he : N = ⊥ := (N.eq_bot_iff_forall).mpr fun x hx =>
        congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : N) 1)
      rw [zero_add]
      exact hq.equiv ((QuotientGroup.quotientMulEquivOfEq he).trans QuotientGroup.quotientBot)
    | succ j =>
      have hl (k : ℕ) (hk : k < j+1) : At (k+a) (G ⧸ residual.lifted k N) :=
        ih k hk _ (residual.interval k N) (hq.equiv
          (QuotientGroup.quotientQuotientEquivQuotient _ _ (residual.lifted_le k N)).symm)
      have hw := residual.witness hn
      rw [Nat.succ_add]
      apply Witness.at_succ (F := residual.lifted j N)
      refine ⟨hw.1.equiv ((residual j N).equivMapOfInjective N.subtype N.subtype_injective),
        hl j (by omega),?_⟩
      intro T _ _ _ _ p hp
      let e := (residual j N).equivMapOfInjective N.subtype N.subtype_injective
      obtain ⟨ht,hc⟩ := paid_iff.mp (hw.2.2 T (p.comp e.toMonoidHom) (hp.comp e.surjective))
      let k := j+1-price T
      have hk : k < j+1 := Nat.sub_lt (Nat.succ_pos _) (price_pos T)
      refine ⟨by omega,residual.lifted k N,inferInstance,?_,?_⟩
      · rw [show j+a+1-price T = k+a by unfold k; omega]
        exact hl k hk
      rintro _ ⟨d,hd,rfl⟩
      exact (hc d hd).descend e.toMonoidHom e.surjective fun x => Subtype.ext rfl

theorem At.exact (f : G →* H) (hf : Function.Surjective f) (hk : At b f.ker)
    (hh : At a H) : At (b+a) G :=
  extension f.ker hk (hh.equiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm)

theorem At.kernel (f : G →* H) (hk : At b f.ker) (hr : At a f.range) : At (b+a) G :=
  extension f.ker hk (hr.equiv (QuotientGroup.quotientKerEquivRange f).symm)

end GI.Height

