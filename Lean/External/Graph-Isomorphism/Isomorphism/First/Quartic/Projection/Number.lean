module

public import Isomorphism.First.Alternative.Short.Second.Visible
public import Isomorphism.First.Alternative.Short.Number.Coset

@[expose] public section

/-!
# Numbering both sides of a top projection

The formula reads only the original projected packet. The local
permutations act on the destination blocks of the outer permutation.
The same numbering is used for input comparisons and output cosets.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image ShortRead ShortRead.Second

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

def degree {d : ℕ} (t : TopQuestion d) := t.q + t.q * t.J.degree

def localNumber {d : ℕ} (t : TopQuestion d) :
    Numbered t.J.degree t.J.degree t.J.cover.group where
  action := t.J.cover.group.subtype
  injective := t.J.cover.group.subtype_injective
  gens := t.J.cover.generators
  generated := t.J.cover.generated
  classBound := GammaHat.of_injective t.J.cover.group.subtype t.J.cover.group.subtype_injective
    (GammaHat.perm (by simp))

abbrev number {d : ℕ} (t : TopQuestion d) : t.Source →* Perm (degree t) :=
  Wreath.numbered t.q t.J.cover.group.subtype

theorem faithful {d : ℕ} (t : TopQuestion d) : Function.Injective (number t) :=
  Wreath.numbered_injective _ _ t.J.cover.group.subtype_injective

structure Coset (Γ : Context α) {n : α → ℕ} (x : ∀ a, GeneratorCoset (Perm (n a))) : Prop where
  gens : PermList Γ (fun a => (x a).generators)
  rep : Scan.Table Γ (fun a => (x a).rep)

theorem parse_project (h : Word Γ (fun a => project (N a) (t a))) :
    Num Γ N ∧ ShortRead.Packet Γ (fun a => (t a).packet) := by
  have hn := h.headField.congr fun _ => field_zero _ _
  have w := (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  exact ⟨hn, parseExact (p := fun a => (t a).packet) w⟩

theorem numbered (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (x : ∀ a, GeneratorCoset (t a).Source)
    (h : ShortRead.Rows Γ (fun a => Faithful.Packet.rows (x a))) :
    Coset Γ (fun a => (x a).project (number (t a))) := by
  let xs := fun a => (x a).generators
  let n := fun a => (xs a).length
  have hl : Num Γ n := h.count.congr fun _ => List.length_map _
  have rows := ShortRead.Rows.mapped (l := xs) (f := fun _ => Faithful.Packet.row) h
  have letters := row_table (fun z : Σ a, Fin (n a) => localNumber (t z.1))
    (fun z => (xs z.1).get z.2) (p.degree.liftFin n) (p.blocks.liftFin n) rows
  exact ⟨Atom.Probe.mapTables (l := xs) (n := fun a => degree (t a))
    (fun a => number (t a)) hl letters,
    row_table (fun a => localNumber (t a)) (fun a => (x a).rep) p.degree p.blocks h.rep⟩

theorem answer_some {x : ∀ a, GeneratorCoset (t a).Source}
    (h : Coset Γ (fun a => (x a).project (number (t a)))) :
    Word Γ (fun a => answer (t a) (some (x a))) :=
  (Word.bit _ true).append (Word.append h.gens h.rep)

end GI.RAM.QuarticProjection
