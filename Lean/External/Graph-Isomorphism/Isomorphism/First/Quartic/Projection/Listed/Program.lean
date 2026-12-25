module

public import GIMachine.First.Quartic.Projection.Listed.Anchor.Result
public import Isomorphism.First.Quartic.Projection.Listed.Compute
public import Isomorphism.First.Quartic.Projection.Compare

@[expose] public section

/-!
# The listed quotient branch of top projection

The exact order test supplies the size of the regular anchor action.
All intermediate answers retain both components until the final
projection to the first source coset. The count of recursive visits
follows from the number of slots alone.
-/

namespace GI.RAM.QuarticProjection.Listed

open GI.Faithful GI.Position.Equalizer Formula ShortRead.Second

variable {α : Type} {Γ : Context α} {d N B : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem visible (h : ShortRead.Packet Γ (fun a => (t a).packet))
    (hb : Num Γ B) (hord : ∀ a, (t a).J.order ≤ B a)
    (hq : ∀ a, 2^(t a).q ≤ B a) : Visible Γ (fun a => model (t a)) := by
  have hn := Cyclic.points_num (t := t) h
  have ho := order_num (t := t) h hb hord
  have hy : Num Γ (fun a => Fintype.card (model (t a)).Y) := by
    apply (hn.add (h.blocks.mul ho)).congr
    intro a
    rw [← Nat.card_eq_fintype_card]
    exact (t a).space_card.symm
  refine ⟨hn,h.blocks,hy,⟨B,hb,hq⟩,
    Spread.visible _ (fun a => Spread.outer_model (t a)) h.blocks,?_⟩
  intro β Δ e inc i hi
  exact Anchor.listed (fun b => t (e b)) i (h.blocks.weaken inc)
    (h.degree.weaken inc) hi (Word.weaken h.rels inc)

theorem fromPacket (h : ShortRead.Packet Γ (fun a => (t a).packet))
    (hb : Num Γ B) (hord : ∀ a, (t a).J.order ≤ B a)
    (hq : ∀ a, 2^(t a).q ≤ B a) :
    Word Γ (fun a => answer (t a) (t a).listed) := by
  let M := fun a => model (t a)
  let p : ∀ a, (M a).Pair := fun a => input (t a).pair
  have V := visible (t := t) h hb hord hq
  have run := compute_word M p V (Cyclic.product (t := t) h)
  have proj := Cyclic.project (fun a => (M a).u) (fun a => (M a).inj)
    (fun a => Sift.fastMember (M a).R.action (M a).R.points)
    (fun a => Sift.fastMember_correct _ (M a).R.injective _ (M a).R.complete)
    (fun a => ((M a).run (p a)).answer) V.hn run
  refine proj.congr ?_
  intro a
  unfold TopQuestion.listed intersect GI.Position.Equalizer.run
  rw [Fintype.card_fin]
  rfl

theorem word (h : Word Γ (fun a => project (N a) (t a))) (hb : Num Γ B)
    (hord : ∀ a, (t a).J.order ≤ B a) (_hvis : ∀ a, (t a).visits ≤ (B a)^6)
    (hq : ∀ a, 2^(t a).q ≤ B a) :
    Word Γ (fun a => answer (t a) (t a).listed) :=
  fromPacket (t := t) (parse_project (N := N) (t := t) h).2 hb hord hq

theorem listing : Listing := @word

end GI.RAM.QuarticProjection.Listed
