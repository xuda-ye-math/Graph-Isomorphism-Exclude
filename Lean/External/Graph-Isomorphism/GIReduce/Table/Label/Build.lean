module

public import GIReduce.Table.Label.Prepare
public import GITheory.Table.Label.Transversal

@[expose] public section

/-!
# Certified construction of sparse subgroup schemes

The constructors here carry only the subgroup and action data. They
accept no input table or answer to a matching problem. In particular
a split with index one is discarded and consumes no node or budget.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m W a b c : ℕ}
    {R : Numbered d s G} {M N K T P Q : Subgroup H}

theorem Scheme.Fits.enlarge {D : Scheme H M K} (h : D.Fits a b) (hb : b ≤ c) : D.Fits a c := by
  induction h with
  | point p ha ht => exact .point p ha (ht.trans hb)
  | group n le _ _ ih₁ ih₂ => exact .group n le (ih₁ hb) (ih₂ hb)
  | refine e hi he hh _ => exact .refine e hi (he.trans hb) hh

structure Built (M K : Subgroup H) (d W a b : ℕ) where
  plan : Scheme H M K
  bounded : plan.BoundedBy d W
  fits : plan.Fits a b

namespace Built

def enlarge (z : Built M K d W a b) (h : b ≤ c) : Built M K d W a c :=
  ⟨z.plan,z.bounded,z.fits.enlarge h⟩

def partition (n : Name N) (le : M ≤ N) (hn : n.gens.length ≤ W)
    (low : Built M N d W a b) (high : Built N K d W c b) : Built M K d W (a+c) b :=
  ⟨.group n le low.plan high.plan, ⟨hn,low.bounded,high.bounded⟩,
    .group n le low.fits high.fits⟩

def refine (e : Refinement M K P Q) (hp : e.lower.gens.length ≤ W)
    (hq : e.upper.gens.length ≤ W) (hi : e.reps.length ≤ W)
    (he : P = M → Q = K) (child : Built P Q d W a b)
    (hb : e.reps.length * b ≤ c) : Built M K d W a c :=
  if ht : 2 ≤ e.reps.length then
    ⟨.refine e child.plan,⟨hp,hq,hi,child.bounded⟩,.refine e ht hb child.fits⟩
  else
    let hm := e.valid.eq_of_one ht
    let hz := (Nat.le_mul_of_pos_left _ e.valid.positive).trans hb
    cast (congrArg₂ (fun P Q => Built P Q d W a c) hm (he hm)) (child.enlarge hz)

end Built

variable {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} {A B : Finset (Fin n)}
    (S : Scope R H)

structure Limits (p : Layer ρ σ) (s d W : ℕ) : Prop where
  compressed : s ^ 2 ≤ W
  size : n ≤ W
  subsets : 2 ^ m ≤ W
  order : ∀ j, d < (p.children j).points.length →
    min (Nat.card (p.children j).action.toPerm.range) (2 ^ (p.children j).points.length) ≤ W

structure Input (ρ : RightAction H (Fin n)) (A : Finset (Fin n)) (M K T : Subgroup H) where
  domain : Domain ρ A M K T
  actors : Name M
  common : Name T

namespace Input

variable (z : Input ρ A M K T)

def low (hb : Preserves ρ M B) :
    Input ρ (A \ B) M (middle ρ B M T) (T ⊓ ρ.atPoints B) :=
  ⟨z.domain.low hb,z.actors,z.common.restrict S ρ B⟩

def high (hb : Preserves ρ M B) : Input ρ B (middle ρ B M T) K T :=
  ⟨z.domain.high hb,z.common.intermediate S ρ B z.actors,z.common⟩

def point (p : Layer ρ σ) (h : Limits p s d W) (ha : A.card = 1) (hb : 1 ≤ b) :
    Built M K d W A.card b :=
  let x := Subset.Domain.single A ha
  let q := z.domain.point p x (Subset.Domain.single_eq _ ha)
  ⟨.point q,⟨h.size,h.subsets,h.order⟩,.point q ha.ge hb⟩

def partition (hs : s ^ 2 ≤ W) (hb : B ⊆ A)
    (low : Built M (middle ρ B M T) d W (A \ B).card b)
    (high : Built (middle ρ B M T) K d W B.card b) : Built M K d W A.card b :=
  let eq : (A \ B).card + B.card = A.card := by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)]
  cast (congrArg (fun a => Built M K d W a b) eq)
    (Built.partition (z.common.intermediate S ρ B z.actors) le_sup_right
      ((z.common.intermediate_length S ρ B z.actors).trans hs) low high)

end Input

end GI.Tables.Label
