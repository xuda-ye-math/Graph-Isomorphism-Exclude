module

public import GITheory.FPT.Local

@[expose] public section

/-!
# Pricing the height of the actual outer image

Only the height of the action on the outer quotient enters the residual
argument. It is enough to bound that subgroup directly. No outer action
has to be removed when the simple group is of type II.
-/

namespace GI.Height

open Function Subgroup OuterBudget

variable {G T : Type} [Group G] [Finite G] [Group T] [Finite T] [IsSimpleGroup T]
    {F D : Subgroup G} [F.Normal] {p : F →* T} {a b j : ℕ}

theorem Paid.by_stabilizer_at [D.Normal] (hp : Surjective p)
    (hd : D ≤ stabilizer p) (ha : At a (G ⧸ D))
    (ho : TypeI T → Fits T b) (hb : price T + (b + a) ≤ j) :
    Paid j p := by
  let f := (stabilizer.action hp).comp (inclusion hd)
  let q := (QuotientGroup.mk' (Simple.inner T)).comp f
  refine ⟨by omega,residual.lifted b D,inferInstance,
    (residual.lifted_bound D ha b).mono (by omega),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · exact fun y => (hd x.property y).mpr
  intro ht
  have hk : q x = 1 := MonoidHom.mem_ker.mp (residual.kills (ho ht q.range) hx)
  have hi : f x ∈ Simple.inner T := (QuotientGroup.eq_one_iff (f x)).mp hk
  exact (stabilizer.action_inner hp (inclusion hd x)).mp hi

theorem Paid.by_index_at (hp : Surjective p)
    (ho : TypeI T → Fits T b)
    (hb : price T + (b + 256 * multiplier * Nat.card (G ⧸ stabilizer p)) ≤ j) : Paid j p := by
  let f := MulAction.toPermHom G (G ⧸ stabilizer p)
  have hh : At (256 * multiplier * Nat.card (G ⧸ stabilizer p)) (G ⧸ f.ker) :=
    (At.permutation f.range).equiv (QuotientGroup.quotientKerEquivRange f).symm
  exact by_stabilizer_at hp ((stabilizer p).normalCore_eq_ker.ge.trans (stabilizer p).normalCore_le)
    hh ho hb

theorem At.single_of_fits (F : Subgroup G) [F.Normal] [IsSimpleGroup F] [Group.IsPerfect F]
    (ha : At a (G ⧸ F)) (he : TypeI F → Fits F b) :
    At (max (1+a) (price F+b)) G := by
  let j := max (1+a) (price F+b)
  have h1 : 1+a ≤ j := le_max_left _ _
  have h2 : price F+b ≤ j := le_max_right _ _
  have h : Detected (j-1+1) F := by
    intro x _ hx
    refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,
      MonoidHom.id F,Function.surjective_id,?_,hx⟩
    apply Paid.by_stabilizer_at (D := ⊤) Function.surjective_id _ (At.top G 0) he (by omega)
    intro g _ y
    exact map_eq_one_iff (MulAut.conjNormal g : MulAut F) (MulAut.conjNormal g).injective
  exact ((h.witness (ha.mono (by omega))).at_succ).mono (by omega)

theorem coarse_paid_of_low [Group.IsPerfect T]
    (p : F →* T) (hp : Surjective p) (outer : TypeI T → LowAt CFSG.Scale.floor T) (n m k u v : ℕ)
    (hn : CFSG.Scale.floor ≤ n) (he : n = m+k) (hf : volume F ≤ k) (hu : price T ≤ u)
    (hv : v ≤ u) (ha : At (v + slack m) (G ⧸ F)) :
    Paid (u + slack n - 1) p := by
  have hr := (stabilizer.index hp).trans hf
  rcases le_total n (Nat.card (G ⧸ stabilizer p)^2) with h|h
  · have hs := slack.wide (CFSG.Scale.floor_ge.trans hn) he h (volume.pos T) hr
    have ht := price_le_cap T
    exact Paid.by_top ha (by omega)
  by_cases hi : TypeI T
  · have hx := (volume.image p hp).trans hf
    obtain ⟨e,hb,hd⟩ := (outer hi).at_volume hn (by omega)
    have hs := slack.narrow (CFSG.Scale.floor_ge.trans hn) h hb
    exact Paid.by_index_at hp (fun _ => hd) (by omega)
  have hs := slack.narrow (CFSG.Scale.floor_ge.trans hn) h (e := 0) (by simp)
  exact Paid.by_index_at (b := 0) hp (fun ht => (hi ht).elim) (by omega)

end GI.Height
