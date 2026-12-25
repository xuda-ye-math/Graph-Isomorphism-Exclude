module

public import Isomorphism.First.Quartic.Projection.Scan
public import Isomorphism.First.Quartic.Projection.Unlisted

@[expose] public section

/-!
# Combining the order and relative-index tests

The listing formula is used precisely on packets passing the first
test. On all other packets both relative-index searches run within the
same cap. A referral carries the entire input needed by the next program.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image ShortRead.Second

abbrev Listing : Prop :=
  ∀ {α : Type} {Γ : Context α} {d N B : α → ℕ} {t : ∀ a, TopQuestion (d a)},
    Word Γ (fun a => project (N a) (t a)) → Num Γ B →
    (∀ a, (t a).J.order ≤ B a) → (∀ a, (t a).visits ≤ (B a)^6) →
    (∀ a, 2^(t a).q ≤ B a) → Word Γ (fun a => answer (t a) (t a).listed)

def scanned {d : ℕ} (N : ℕ) (t : TopQuestion d) : Bits :=
  match t.scan (projectedCap d N) with
  | none => true :: capped N t
  | some r => false :: answer t r

def compared {d : ℕ} (N : ℕ) (t : TopQuestion d) : Bits :=
  if t.J.order ≤ projectedCap d N then false :: answer t t.listed else scanned N t

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem scanned_word (h : Word Γ (fun a => capped (N a) (t a))) :
    Word Γ (fun a => scanned (N a) (t a)) := by
  obtain ⟨hb, hp⟩ := parse_capped (N := N) (t := t) h
  have reply := scan_word (N := N) (t := t) hp hb
  apply (Word.iteTop reply ((Word.bit _ false).append (reply.drop (Num.const _ 1)))
    ((Word.bit _ true).append h)).congr
  intro a
  dsimp only [scanned]
  cases (t a).scan (projectedCap (d a) (N a)) <;> rfl

theorem compared_word (L : Listing) (h : Word Γ (fun a => capped (N a) (t a)))
    (small : ∀ a, (t a).measure ≤ N a) : Word Γ (fun a => compared (N a) (t a)) := by
  obtain ⟨hb, hp⟩ := parse_capped (N := N) (t := t) h
  have p := (parse_project (N := N) (t := t) hp).2
  let test := fun a => (t a).J.order ≤ projectedCap (d a) (N a)
  have mark := order_test (J := fun a => (t a).J) p.degree p.gens p.rels hb
  apply cases_word mark
  · let ι := @Subtype.val α test
    have q (a : Subtype test) : 2^(t a.val).q ≤ projectedCap (d a.val) (N a.val) := by
      have hn := (by decide : 0 < 16).trans_le ((t a.val).min_measure.trans (small a.val))
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (t a.val).short).trans
        ((Scales.mk _).W_le_F.trans (Nat.le_mul_of_pos_right _ hn))
    have w := L (t := fun a : Subtype test => t a.val) (N := fun a => N a.val)
      (hp.reindex ι) (hb.reindex ι) (fun a => a.property)
      (fun a => (t a.val).visits_cap (small a.val)) q
    exact ((Word.bit _ false).append w).congr fun a => (ite_eq_left a.property).symm
  · let ι := @Subtype.val α (fun a => ¬test a)
    exact ((scanned_word (N := N) (t := t) h).reindex ι).congr
      fun a => (ite_eq_right a.property).symm

abbrev Task := {x : Job // x.t.measure ≤ x.N}

theorem compare_input (L : Listing) :
    Word (Restrict.single (fun a : Task => capped a.val.N a.val.t))
      (fun a => compared a.val.N a.val.t) :=
  compared_word (d := fun a : Task => a.val.d) (N := fun a => a.val.N) (t := fun a => a.val.t)
    L (Restrict.input _) (fun a => a.property)

end GI.RAM.QuarticProjection
