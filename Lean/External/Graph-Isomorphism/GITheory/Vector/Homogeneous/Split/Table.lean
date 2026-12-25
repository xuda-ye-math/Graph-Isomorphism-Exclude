module

public import GITheory.Vector.Homogeneous.Split.Core

@[expose] public section

/-!
# The table of smaller vector problems

Each ordered block pair is aligned by an element of the old kernel.
Pulling its child solution set back along the stabilizer map and
undoing alignment gives the entire entry in the ambient group.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace System

variable (S : System ρ K I) {Q : Type} [Group Q] (p : Types.Projection K Q)
    (x y : V) {i j : I} {w : G}

def table : Table G I := fun a b =>
  {g | S.τ.act a g = b ∧ ρ.act g (S.cut a x) = S.cut b y}

theorem compatible : Compatible S.τ (S.table x y) where
  moves _ _ _ h := h.1
  ternary _ _ _ _ _ _ _ hg hh hk :=
    ⟨S.τ.act_ternary hg.1 hh.1 hk.1,ρ.vectors.act_ternary hg.2 hh.2 hk.2⟩

theorem table_matches : Matches S.τ (S.table x y) = {g | ρ.act g x = y} := by
  ext g
  constructor
  · intro h
    apply S.separate
    intro b
    have he := (S.move (S.τ.act b g⁻¹) g x).trans (h _).2
    rwa [RightAction.inv_act] at he
  · intro h a
    exact ⟨rfl,(S.move a g x).symm.trans (congrArg (S.cut _) h)⟩

def wanted (i : I) (w : G) (y : V) : S.W i := S.column i (ρ.act w⁻¹ y)

theorem wanted_val (hw : S.τ.act i w = j) : (S.wanted i w y).val = ρ.act w⁻¹ (S.cut j y) := by
  have he := S.move j w⁻¹ y
  rw [(S.τ.act_eq_iff _ _ _).mp hw] at he
  exact he

def localHits (i : I) (w : G) (x y : V) : Set (S.Local p i) :=
  {g | (S.localLinear p i).act g (S.column i x) = S.wanted i w y}

theorem hit_iff (hw : S.τ.act i w = j) (g : S.L i) :
    S.send p i g ∈ S.localHits p i w x y ↔ g.val * w ∈ S.table x y i j := by
  have hg : S.τ.act i g.val = i := g.property
  have he : S.τ.act i (g.val*w) = j := by rw [RightAction.act_mul,hg,hw]
  change (S.localLinear p i).act (S.send p i g) (S.column i x) = S.wanted i w y ↔ _ ∧ _
  rw [S.localLinear_send,and_iff_right he,← Subtype.val_inj,S.wanted_val y hw,ρ.act_mul]
  exact eq_comm.trans (ρ.vectors.act_eq_iff _ _ w).symm

theorem localHits_image (hw : S.τ.act i w = j) :
    (fun g : S.L i => g.val*w) '' (S.send p i ⁻¹' S.localHits p i w x y) =
      S.table x y i j := by
  ext g
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (S.hit_iff p x y hw t).mp ht
  intro hg
  have hm : g*w⁻¹ ∈ S.L i := by
    change S.τ.act i (g*w⁻¹) = i
    rw [RightAction.act_mul,hg.1,← hw,RightAction.act_inv]
  refine ⟨⟨_,hm⟩,(S.hit_iff p x y hw _).mpr ?_,inv_mul_cancel_right _ _⟩
  change g*w⁻¹*w ∈ _
  rwa [inv_mul_cancel_right]

theorem entries (D : Model ρ K) (a b : I) :
    ∃ w : K, S.τ.act a w.val = b ∧
      (fun g : S.L a => g.val*w.val) '' (S.send p a ⁻¹' S.localHits p a w.val x y) =
        S.table x y a b := by
  obtain ⟨w,hw⟩ := D.transitive S a b
  exact ⟨w,hw,S.localHits_image p x y hw⟩

theorem count [Fintype I] : Fintype.card (I × I) = Fintype.card I ^ 2 := by
  rw [Fintype.card_prod,pow_two]

end System
end GI.Vector.Homogeneous.Split
