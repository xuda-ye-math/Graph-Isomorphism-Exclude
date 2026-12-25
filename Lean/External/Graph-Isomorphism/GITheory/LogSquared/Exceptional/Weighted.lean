module

public import GITheory.LogSquared.Exceptional.Valency

@[expose] public section

/-!
# Recognition and solvability for root groups with additive field coordinates
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)
    {F : ι → Type*} [∀ i, Field (F i)] (w : RootWeights D.H D.X F)
    (hp : (w.reindex (fun i : {i // D.pos i} => i.val)).Separated)
    (hn : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Separated)

include w hp hn in
theorem injective_weights (sep : D.Separated) : Function.Injective D.X := by
  intro i j he
  by_cases hi : D.pos i
  · have hj := D.positive_of_le sep (he ▸ D.X_le_U hi : D.X j ≤ D.U)
    exact congrArg Subtype.val (hp.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he)
  have hj : ¬ D.pos j := fun hj => hi (D.positive_of_le sep (he.symm ▸ D.X_le_U hj))
  exact congrArg Subtype.val (hn.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he)

variable [Finite G] [IsMulCommutative D.H] [∀ i, Finite (F i)]
    (h : Walls D) (cells : D.Cells) (desc : Descent D)
    {p : ℕ} [Fact p.Prime] (hu : IsPGroup p D.U) (ht : ¬ p ∣ Nat.card D.H)
    (hd : Disjoint D.opposite D.U) (conj : ∃ g, conjSub g D.U = D.opposite)
    (hs : w.Squares) (hq : ∀ i, 4 ≤ Nat.card (F i))
    (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
    (cv : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Coordinates D.opposite)

include w hp hn h cells desc hu ht hd conj hs hq cu cv

theorem weighted : System D (pair D.U D.H) := by
  let B := D.forgetSimple
  have : IsMulCommutative B.H := (inferInstance : IsMulCommutative D.H)
  have sep := D.separated_of_weights w hd
  have hl := D.laws_of_action h.toActionLaws
  have ha := B.pair_opposite w hl sep cells conj hd hs hq cu
  have hU : ∀ a : pair D.U D.H, D.U.map a.val.toMonoidHom = D.U :=
    fun a => ((mem_pair _ _ _).mp a.property).1
  have hH : ∀ a : pair D.U D.H, D.H.map a.val.toMonoidHom = D.H :=
    fun a => ((mem_pair _ _ _).mp a.property).2
  refine ⟨w.permutes_of_sides D.pos hp hn cu cv hU ha hH,injective_weights D w hp hn sep,
    h,sep,hU,?_,hH,desc⟩
  have cop : Nat.Coprime (Nat.card D.U) (Nat.card D.H) := by
    obtain ⟨k,hk⟩ := hu.exists_card_eq
    rw [hk]
    exact (Nat.Prime.coprime_pow_of_not_dvd Fact.out ht).symm
  exact torus_normalizer B hl (cu.centralizer_of_squares (fun i => hs i.val) (fun i => hq i.val))
    cop sep cells

theorem weighted_outer [Finite ι] (hc : Thin D) (gen : D.Generated) :
    Group.IsSolvable (Simple.Outer G) := by
  let B := D.forgetSimple
  have : IsMulCommutative B.H := (inferInstance : IsMulCommutative D.H)
  have s := weighted D w hp hn h cells desc hu ht hd conj hs hq cu cv
  have : Group.IsSolvable (pair D.U D.H) := by
    apply s.of_thin hc
    apply (Group.isSolvable_def _).mpr
    let A := pair D.U D.H
    exact ⟨2,(w.reindex (signed D)).metabelian (A.subtype.comp s.action.ker.subtype)
      s.fixed (fun a => s.torus a.val) (fun i => hs (signed D i))
      (A.subtype_injective.comp s.action.ker.subtype_injective) (signed_generate D gen)⟩
  exact Group.isSolvable_of_surjective (f := project D.U D.H) (B.pair_onto (D.laws_of_action h.toActionLaws)
    s.sep cells hu ht)

end GI.LogSquared.Exceptional
end

