module

public import GIReduce.Bound.Layers.Terminal

@[expose] public section

/-!
# Supplying the terminal layer to the remaining procedure

The remaining procedure receives the upper generators as data. They
are obtained from the actual final search node, with no choice of
generators from an abstract existence proof.
-/

namespace GI.Faithful.Layer

open GI.ChiefStep

variable {d k N cap : ℕ} {J : TopBase d} {B : Slice J}

structure Barrier (J : TopBase d) (cap : ℕ) where
  upper : Slice J
  strict : J.cover.denominator < upper.group
  large : cap < Nat.card (sectionGroup J.cover.denominator upper.group)
  kind : (Slice.start J).Classified upper

theorem Barrier.obstruction (w : Barrier J cap) : Large J.cover.denote cap :=
  ⟨sectionGroup J.cover.denominator w.upper.group,section_normal,w.large,w.kind⟩

def Plan.barrier : {B : Slice J} → (P : Plan cap B) →
    (h : J.cover.denominator ≤ P.last.group) → P.last.group ≠ ⊤ →
    Barrier (P.last.enlarge h) cap
  | _, .done _ ht, _, hn => False.elim (hn ht)
  | _, .stop B z hw, _, _ =>
    ⟨⟨z.upper.group,z.upper.normal,z.upper.gens,z.upper.generated,z.upper.length⟩,
      z.strict,hw.trans_eq (B.width_eq z.upper z.strict.le),z.classified⟩
  | _, .step _ _ _ next, h, hn => next.barrier h hn

end GI.Faithful.Layer

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer

variable {d k N : ℕ} (t : TopQuestion d)

def barrier (h : BeyondPowers k N t) (he : t.J.cyclicLifts = [])
    (hf : (t.reduced N).tryTerminal (N^26) = none) :
    Barrier (t.reduced N).J (projectedCap d (N^26)) :=
  (t.route N).barrier (t.route N).ascending (by
    intro ht
    have hu : (t.reduced N).J.order = 1 := by
      rw [TopBase.order_eq]
      change Nat.card (t.J.cover.group ⧸ (t.route N).last.group) = 1
      rw [← Subgroup.index_eq_card,ht,Subgroup.index_top]
    have hl := (t.reduced_failed h he hf).1.1.2.1
    have hm := (t.reduced N).min_measure.trans
      ((t.reduced N).size_cap (t.reduced_small h he).1)
    omega)

end GI.Faithful.TopQuestion
