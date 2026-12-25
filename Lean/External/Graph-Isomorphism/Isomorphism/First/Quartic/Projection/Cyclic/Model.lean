module

public import Isomorphism.First.Quartic.Projection.Cyclic.Service
public import Isomorphism.First.Quartic.Projection.Cyclic.Filter
public import Isomorphism.First.Quartic.Projection.Order
public import Isomorphism.First.Quartic.Projection.Wide.Relations

@[expose] public section

/-!
# The listed equality model at one cyclic power

Passing from the original local quotient to a power quotient only
changes the denominator. In particular the two source actions and
the encoding of their correlated cosets are independent of the level.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful GI.Bound Formula First First.Image

def model {d : ℕ} (t : TopQuestion d) (j : ℕ) : Listed.Model :=
  letI := (t.J.level j).eqDenote
  letI := (t.J.level j).enumeration
  { S := t.Source
    H := (t.J.level j).cover.denote
    Y := t.LayerSpace j
    source := inferInstance
    base := inferInstance
    eqS := inferInstance
    eqY := inferInstance
    finite := inferInstance
    q := t.q
    n := t.points
    w := t.powerTarget j
    u := t.faithful
    inj := t.faithful_injective
    R := t.domain j }

theorem card {d : ℕ} (t : TopQuestion d) (j : ℕ) :
    Fintype.card (model t j).Y = t.points + t.q * (t.J.level j).order := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (t.LayerSpace j) = _
  rw [TopQuestion.LayerSpace,Nat.card_sum,Nat.card_fin,Nat.card_prod,Nat.card_fin,
    (t.J.level j).order_eq]

theorem reserve {d N : ℕ} (t : TopQuestion d) (h : FitsPowers N t) :
    2^t.q ≤ projectedCap d N := by
  have hn := t.min_measure.trans h.1
  exact (Nat.pow_le_pow_right (by decide) t.short).trans
    ((Scales.mk d).W_le_F.trans (Nat.le_mul_of_pos_right _ (by omega)))

variable {α : Type} {Γ : Context α} {d j N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem relations (h : ShortRead.Packet Γ (fun a => (t a).packet)) (hj : Num Γ j) :
    PermList Γ (fun a => ((t a).J.level (j a)).cover.relations.map
      ((t a).J.level (j a)).cover.group.subtype) :=
  Wide.relations (J := fun a => (t a).J) h.degree h.lifts h.rels hj

theorem order (h : ShortRead.Packet Γ (fun a => (t a).packet)) (hj : Num Γ j)
    (hc : Num Γ (fun a => projectedCap (d a) (N a)))
    (hf : ∀ a, FitsPowers (N a) (t a))
    (lo : ∀ a, 0 < j a) (hi : ∀ a, j a ≤ (t a).J.degree+1) :
    Num Γ (fun a => ((t a).J.level (j a)).order) := by
  have hb := (hc.mul hc).congr (n := fun a => (projectedCap (d a) (N a))^2)
    (fun _ => (pow_two _).symm)
  apply (count_order (J := fun a => (t a).J.level (j a)) h.degree h.gens
    (relations (t := t) h hj) hb).congr
  exact fun a => ite_eq_left (((t a).runPowers_domains (hf a) _ (lo a) (hi a)).1)

theorem domain_size (h : ShortRead.Packet Γ (fun a => (t a).packet))
    (ho : Num Γ (fun a => ((t a).J.level (j a)).order)) :
    Num Γ (fun a => Fintype.card (model (t a) (j a)).Y) :=
  ((points_num (t := t) h).add (h.blocks.mul ho)).congr fun a => (card (t a) (j a)).symm

end GI.RAM.QuarticProjection.Cyclic
