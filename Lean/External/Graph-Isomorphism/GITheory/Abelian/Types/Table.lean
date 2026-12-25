module

public import GITheory.Abelian.Types.Action
public import GITheory.Table.Closure

@[expose] public section

/-!
# A compatible table for vector transport in the principal case

The idempotent columns distinguish all vectors. A label-moving witness
pulls the target column back into the source space, where the comparison
is an ordinary vector transporter for the full label stabilizer.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable [H.Normal]

def column (a : Index ρ H) (v : V) : part a := a.val.val.rangeRestrict v

theorem column_move (a : Index ρ H) (g : G) (v : V) :
    (column ((action ρ H).act a g) (ρ.act g v)).val = ρ.act g (column a v).val := by
  change ρ.act g (a.val.val (ρ.act g⁻¹ (ρ.act g v))) = _
  rw [show ρ.act g⁻¹ (ρ.act g v) = v from ρ.vectors.act_inv v g]
  rfl

omit [H.Normal] in
theorem separate [Finite V] {x y : V}
    (h : ∀ a : Index ρ H, (column a x).val = (column a y).val) : x = y := by
  have := finite_commutant ρ H
  have he (s : List (Index ρ H)) :
      (s.map Subtype.val).sum.val x = (s.map Subtype.val).sum.val y := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.map_cons,List.sum_cons]
      exact congrArg₂ (· + ·) (h a) ih
  obtain ⟨s,hs⟩ := label_sum (1 : ρ.intertwiners H) IsIdempotentElem.one
    (fun z => by rw [one_mul,mul_one])
  have ht := he s
  rw [hs] at ht
  exact ht

variable (ρ H) (x y : V)

def table : Table G (Index ρ H) := fun a b =>
  {g | (action ρ H).act a g = b ∧ ρ.act g (column a x).val = (column b y).val}

theorem compatible : Compatible (action ρ H) (table ρ H x y) where
  moves _ _ _ h := h.1
  ternary _ _ _ _ _ _ _ hg hh hk :=
    ⟨(action ρ H).act_ternary hg.1 hh.1 hk.1,ρ.vectors.act_ternary hg.2 hh.2 hk.2⟩

theorem table_matches [Finite V] :
    Matches (action ρ H) (table ρ H x y) = {g | ρ.act g x = y} := by
  ext g
  constructor
  · intro h
    apply separate (ρ := ρ) (H := H)
    intro b
    have he := (column_move ((action ρ H).act b g⁻¹) g x).trans (h _).2
    rwa [RightAction.inv_act] at he
  · intro h a
    exact ⟨rfl,(column_move a g x).symm.trans
      (congrArg (fun t => (column ((action ρ H).act a g) t).val) h)⟩

variable {ρ H} {a b : Index ρ H} {w : G}

def wanted (a : Index ρ H) (w : G) (y : V) : part a := column a (ρ.act w⁻¹ y)

theorem wanted_val (hw : (action ρ H).act a w = b) :
    (wanted a w y).val = ρ.act w⁻¹ (column b y).val := by
  have he := column_move b w⁻¹ y
  rw [← hw,RightAction.act_inv] at he
  rw [← hw]
  exact he

def hits (a : Index ρ H) (w : G) (x y : V) : Set (stabilizer a) :=
  {g | (localAction a).act g (column a x) = wanted a w y}

theorem hit_iff (hw : (action ρ H).act a w = b) (g : stabilizer a) :
    g ∈ hits a w x y ↔ g.val * w ∈ table ρ H x y a b := by
  have hg : (action ρ H).act a g.val = a := g.property
  have he : (action ρ H).act a (g.val*w) = b := by rw [RightAction.act_mul,hg,hw]
  change (localAction a).act g (column a x) = wanted a w y ↔ _ ∧ _
  rw [and_iff_right he,← Subtype.val_inj,wanted_val y hw,ρ.act_mul]
  exact eq_comm.trans (ρ.vectors.act_eq_iff _ _ w).symm

theorem hits_image (hw : (action ρ H).act a w = b) :
    (fun g : stabilizer a => g.val*w) '' hits a w x y = table ρ H x y a b := by
  ext g
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (hit_iff x y hw t).mp ht
  · intro hg
    have hm : g*w⁻¹ ∈ stabilizer a := by
      change (action ρ H).act a (g*w⁻¹) = a
      rw [RightAction.act_mul,hg.1,← hw,RightAction.act_inv]
    refine ⟨⟨_,hm⟩,(hit_iff x y hw _).mpr ?_,inv_mul_cancel_right _ _⟩
    change g*w⁻¹*w ∈ _
    rwa [inv_mul_cancel_right]

end GI.Abelian.Types
