module

public import GITheory.Group.Services.Search.Partition

@[expose] public section

/-!
# A simultaneous level of the primitive block forest

A refinement is admissible when it splits every class whose size
exceeds the square-root threshold. Starting at equality, scan the
ordered pairs once. Join a pair, with all its invariant consequences,
exactly when the refinement stays admissible. Rejection is permanent
because admissibility passes to finer relations.
-/

namespace GI.Service.Partition

variable {G X : Type*} [Group G] {D : Domain G X}
    (P : Partition D)

abbrev Block (x : X) := {y // P.r y x}

variable [Fintype X]

def width (x : X) := Fintype.card (P.Block x)

def Large (x : X) : Prop := Fintype.card X < (P.width x)^2

instance (x : X) : Decidable (P.Large x) := by unfold Large; infer_instance

theorem width_pos (x : X) : 0 < P.width x :=
  Fintype.card_pos_iff.mpr ⟨⟨x,P.r.refl x⟩⟩

theorem width_le (x : X) : P.width x ≤ Fintype.card X :=
  Fintype.card_le_of_injective _ Subtype.val_injective

theorem width_eq {x y : X} (h : P.r x y) : P.width x = P.width y :=
  Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl X) fun _ =>
    ⟨fun e => P.r.trans e h,fun e => P.r.trans e (P.r.symm h)⟩)

theorem width_act (x : X) (g : G) : P.width (D.ρ.act x g) = P.width x := by
  symm
  refine Fintype.card_congr (Equiv.subtypeEquiv (D.ρ.actEquiv g) fun y => ?_)
  change P.r y x ↔ P.r (D.ρ.act y g) (D.ρ.act x g)
  exact ⟨fun h => P.invariant h g,fun h => by simpa using P.invariant h g⁻¹⟩

/-- Every large block must split. The maximality test below will
ensure that small blocks stay intact. -/
def Admissible (r : Setoid X) : Prop :=
  r ≤ P.r ∧ ∀ x, P.Large x → ∃ y, P.r y x ∧ ¬ r y x

theorem admissible_mono {r t : Setoid X} (h : P.Admissible t) (he : r ≤ t) :
    P.Admissible r := by
  refine ⟨he.trans h.1, fun x hx => ?_⟩
  obtain ⟨y,hy,hn⟩ := h.2 x hx
  exact ⟨y,hy,fun e => hn (he e)⟩

theorem admissible_bot : P.Admissible ⊥ := by
  refine ⟨bot_le,fun x hx => ?_⟩
  by_contra! he
  have hi : Subsingleton (P.Block x) :=
    ⟨fun y z => Subtype.ext ((show y.val = x from he _ y.property).trans
      (show z.val = x from he _ z.property).symm)⟩
  have hw : P.width x ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hi
  have hx' := (P.width_pos x).trans_le (P.width_le x)
  exact hx.not_ge ((Nat.pow_le_pow_left hw 2).trans (by simpa))

variable [DecidableEq X] (s : List G) (hs : listGroup s = ⊤)

def discrete (D : Domain G X) : Partition D :=
  ⟨⊥,fun x y => inferInstanceAs (Decidable (x = y)),D.ρ.invariant_bot⟩

instance (Q : Partition D) : Decidable (P.Admissible Q.r) := by
  change Decidable ((∀ x y, Q.r x y → P.r x y) ∧
    ∀ x, P.Large x → ∃ y, P.r y x ∧ ¬ Q.r y x)
  infer_instance

open Blocks

/-- Materialize the closed table before creating the relation tester.
Each query now inspects only this table. -/
@[noinline] def ofTable (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (R : Finset (X × X)) (H : pass D.ρ D.points s R = R) : Partition D :=
  ⟨asSetoid _ _ _ D.covers H,fun x y => inferInstanceAs
    (Decidable ((x,y) ∈ R)),asSetoid_invariant _ _ _ D.covers hs H⟩

def extend (Q : Partition D) (p : X × X) : Partition D :=
  let R := insert p (Finset.univ.filter fun z : X × X => Q.r z.1 z.2)
  ofTable D s hs (close D.ρ D.points s R) (close_fixed D.ρ D.points s R)

theorem extend_contains (Q : Partition D) (p : X × X) :
    Q.r ≤ (extend s hs Q p).r ∧ (extend s hs Q p).r p.1 p.2 := by
  constructor
  · intro x y h
    apply close_contains D.ρ D.points s
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · apply close_contains D.ρ D.points s
    exact Finset.mem_insert_self _ _

theorem extend_le (Q : Partition D) (p : X × X) {r : Setoid X}
    (hr : D.ρ.Invariant r) (hl : Q.r ≤ r) (hp : r p.1 p.2) :
    (extend s hs Q p).r ≤ r := by
  let R := insert p (Finset.univ.filter fun z : X × X => Q.r z.1 z.2)
  have he : Refines R r := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|he
    · exact hp
    exact hl (Finset.mem_filter.mp he).2
  intro x y h
  exact @close_refines _ _ _ _ _ D.ρ D.points s R r hr he (x,y) h

def joinPair (Q : Partition D) (p : X × X) : Partition D :=
  let Q' := extend s hs Q p
  if P.Admissible Q'.r then Q' else Q

theorem joinPair_bounds (Q : Partition D) (p : X × X) (hQ : P.Admissible Q.r) :
    Q.r ≤ (P.joinPair s hs Q p).r ∧ P.Admissible (P.joinPair s hs Q p).r := by
  unfold joinPair
  dsimp only
  split
  · exact ⟨(extend_contains s hs Q p).1,by assumption⟩
  · exact ⟨le_rfl,hQ⟩

theorem joinPair_max (Q : Partition D) (p : X × X) {r : Setoid X}
    (hr : D.ρ.Invariant r) (ha : P.Admissible r)
    (hl : (P.joinPair s hs Q p).r ≤ r) (hp : r p.1 p.2) :
    (P.joinPair s hs Q p).r p.1 p.2 := by
  unfold joinPair at hl ⊢
  dsimp only at hl ⊢
  split at hl
  · rw [ite_eq_left (by assumption : P.Admissible (extend s hs Q p).r)]
    exact (extend_contains s hs Q p).2
  · exact False.elim ((by assumption : ¬ P.Admissible (extend s hs Q p).r)
      (P.admissible_mono ha (extend_le s hs Q p hr hl hp)))


theorem scan (l : List (X × X)) (Q : Partition D) (hQ : P.Admissible Q.r) :
    let T := l.foldl (P.joinPair s hs) Q
    Q.r ≤ T.r ∧ P.Admissible T.r ∧
      ∀ r : Setoid X, D.ρ.Invariant r → P.Admissible r → T.r ≤ r →
        ∀ p ∈ l, r p.1 p.2 → T.r p.1 p.2 := by
  induction l generalizing Q with
  | nil => exact ⟨le_rfl,hQ,by simp⟩
  | cons p l ih =>
    obtain ⟨h1,h2⟩ := P.joinPair_bounds s hs Q p hQ
    obtain ⟨h3,h4,h5⟩ := ih _ h2
    refine ⟨h1.trans h3,h4,?_⟩
    intro r hr ha hl z hz he
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h3 (P.joinPair_max s hs Q _ hr ha (h3.trans hl) he)
    exact h5 r hr ha hl z hz he

def nextLevel : Partition D :=
  (D.points.product D.points).foldl (P.joinPair s hs) (discrete D)

structure MaximalLevel (P Q : Partition D) : Prop where
  admissible : P.Admissible Q.r
  maximal : ∀ r, D.ρ.Invariant r → P.Admissible r → Q.r ≤ r → r ≤ Q.r

theorem nextLevel_maximal : P.MaximalLevel (P.nextLevel s hs) := by
  obtain ⟨_,ha,hm⟩ := P.scan s hs (D.points.product D.points) (discrete D) P.admissible_bot
  refine ⟨ha,fun r hr hb hl x y he => ?_⟩
  exact hm r hr hb hl (x,y) (List.mem_product.mpr ⟨D.covers x,D.covers y⟩) he

end GI.Service.Partition
