module

public import GITheory.Group.Height.FactorAction

@[expose] public section

/-!
# Paying for an action through a normal subgroup

The residual of a normal subgroup is again normal in the ambient
group. If a normal subgroup stabilizes a simple kernel, one further
residual there can kill the induced outer action. This works
simultaneously on all conjugates of that kernel.
-/

namespace GI.Height

open Function Subgroup

variable {G H T : Type} [Group G] [Finite G] [Group H] [Finite H] [Group T]
    {F D : Subgroup G} [F.Normal] {p : F →* T} {a b j : ℕ}

theorem residual.lifted_bound (N : Subgroup G) [N.Normal] (h : At a (G ⧸ N)) (b : ℕ) :
    At (b+a) (G ⧸ lifted b N) :=
  At.extension _ (interval b N) (h.equiv
    (QuotientGroup.quotientQuotientEquivQuotient _ _ (lifted_le b N)).symm)

theorem residual.kills {f : G →* H} (h : At a f.range) : residual a G ≤ f.ker :=
  le (h.equiv (QuotientGroup.quotientKerEquivRange f).symm)

theorem At.derived_subgroup (h : Subgroup.derivedSeries G a = ⊥) (N : Subgroup G) : At a N := by
  have he := Subgroup.map_derivedSeries_le_derivedSeries N.subtype a
  rw [h,le_bot_iff,Subgroup.map_eq_bot_iff,N.subtype.ker_eq_bot_iff.mpr N.subtype_injective,
    le_bot_iff] at he
  exact At.derived he

theorem Paid.by_top (h : At a (G ⧸ F)) (hb : price T + a ≤ j) : Paid j p :=
  ⟨by omega,F,inferInstance,h.mono (by omega),fun _ => Controls.of_mem p⟩

variable [Finite T] [IsSimpleGroup T]

theorem Paid.by_stabilizer [D.Normal] (hp : Surjective p)
    (hd : D ≤ stabilizer p) (ha : At a (G ⧸ D))
    (ho : TypeI T → Subgroup.derivedSeries (Simple.Outer T) b = ⊥) (hb : price T + (b+a) ≤ j) :
    Paid j p := by
  let f := (stabilizer.action hp).comp (inclusion hd)
  let q := (QuotientGroup.mk' (Simple.inner T)).comp f
  refine ⟨by omega,residual.lifted b D,inferInstance,
    (residual.lifted_bound D ha b).mono (by omega),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · exact fun y => (hd x.property y).mpr
  intro ht
  have hh := At.derived_subgroup (ho ht) q.range
  have hk : q x = 1 := MonoidHom.mem_ker.mp (residual.kills hh hx)
  have hi : f x ∈ Simple.inner T := (QuotientGroup.eq_one_iff (f x)).mp hk
  exact (stabilizer.action_inner hp (inclusion hd x)).mp hi

theorem Paid.by_index (hp : Surjective p)
    (ho : TypeI T → Subgroup.derivedSeries (Simple.Outer T) b = ⊥)
    (hb : price T + (b + 256*multiplier*Nat.card (G ⧸ stabilizer p)) ≤ j) : Paid j p := by
  let f := MulAction.toPermHom G (G ⧸ stabilizer p)
  have hh : At (256*multiplier*Nat.card (G ⧸ stabilizer p)) (G ⧸ f.ker) :=
    (At.permutation f.range).equiv (QuotientGroup.quotientKerEquivRange f).symm
  exact by_stabilizer hp ((stabilizer p).normalCore_eq_ker.ge.trans (stabilizer p).normalCore_le)
    hh ho hb

end GI.Height

