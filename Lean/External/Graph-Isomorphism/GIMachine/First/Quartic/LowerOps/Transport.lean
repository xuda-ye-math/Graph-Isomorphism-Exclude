module

public import GIMachine.First.Quartic.LowerOps.Answers
public import GIMachine.First.Atom.General.Orbits.Test

@[expose] public section

/-!
# Orbit tests and exact projected transporters

A transporter search needs only paired generator columns. Restricting
the acting group to the upper endpoint gives the predicate used to
number the parent rows. Its second action need not be faithful.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables GI.Faithful
open Affine.Transversal (Job)

def upper (z : Job) : Numbered z.d z.s z.U where
  action := z.v.comp z.U.subtype
  injective := z.S.base.injective.comp z.U.subtype_injective
  gens := inside z.U z.A.upper z.A.high
  generated := inside_generates _ _ _
  classBound := z.S.base.classBound.subgroup z.U

abbrev restricted (z : Job) := z.ρ.comap z.U.subtype

theorem upper_columns (z : Job) :
    (upper z).gens.map ((upper z).action.prod (restricted z).toPerm) =
      z.A.upper.map z.col := by
  change (inside z.U _ z.A.high).map (z.col ∘ z.U.subtype) = _
  rw [← List.map_map, inside_map]

section

variable {α : Type} {Γ : Context α} {d s n : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    (R : ∀ i, Numbered (d i) (s i) (H i))
    (ρ : ∀ i, RightAction (H i) (Fin (n i)))
    {a b : ∀ i, Fin (n i)}

theorem transport (hs : Num Γ s) (hn : Num Γ n)
    (cols : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm)))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => (Payload.cosetCodec (s i)).option.put
      ((transporter (R i) (ρ i) (a i) (b i)).map (GeneratorCoset.project (R i).action))) := by
  let ps := fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm)
  have header : Word Γ (fun i => Request.header (ps i)) := hs.put.append (hn.put.append cols)
  have req : Word Γ (fun i => Align.request (ps i) (a i) (b i)) :=
    header.append (((ha.add (Num.const _ 1)).put).append (hb.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := ps) (i := a) (j := b) req).congr
  intro i
  exact congrArg (Payload.cosetCodec (s i)).option.put
    (Align.projected (R i) (ρ i) (a i) (b i) (R i).action)

end

theorem reachable (z : Job) (a b : Fin z.n) :
    (transporter (upper z) (restricted z) a b).isSome ↔
      z.p.layer.parent a = z.p.layer.parent b := by
  rw [z.p.same]
  have h := transporter_exact (upper z) (restricted z) a b
  cases e : transporter (upper z) (restricted z) a b with
  | none =>
    rw [e] at h
    refine iff_of_false (by simp) ?_
    rintro ⟨g,hg,hg'⟩
    have he : (⟨g,hg⟩ : z.U) ∈ {t | (restricted z).act a t = b} := hg'
    rw [← h] at he
    exact he
  | some t =>
    rw [e] at h
    have he : t.rep ∈ (GeneratorCoset.interpret (some t)).solutions := mem_rightSet_self _ _
    rw [h] at he
    exact iff_of_true rfl ⟨_, t.rep.property, he⟩

namespace Data

variable {α : Type} {Γ : Context α} {z : α → Job} (h : Data Γ z)
include h

theorem seed :
    Word Γ (fun i => answer (z i) (Orbit.start (z i).S.base)) := by
  apply compact (z := z) (c := fun i => some (Tables.Input.whole (z i).S.base)) h.size
  have gens := Affine.Transversal.left h.toData h.ambient
  apply ((Word.bit _ true).append (Word.append gens (Scan.Table.identity h.size))).congr
  intro i
  change true :: ((Codec.permutation _).list.put ((z i).gens.map (z i).v) ++
    (Codec.permutation _).put 1) = true :: ((Codec.permutation _).list.put
    ((z i).gens.map (z i).v) ++ (Codec.permutation _).put ((z i).v 1))
  rw [map_one]

theorem inside {a b : ∀ i, Fin (z i).n} (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => Image.bit ((z i).p.layer.parent (a i) = (z i).p.layer.parent (b i))) := by
  have cols : Scan.Batch Γ (fun i => (upper (z i)).gens.map
      ((upper (z i)).action.prod (restricted (z i)).toPerm)) :=
    Word.congr h.high (fun i => congrArg
      (Packet.columnCodec (z i).s (z i).n).list.put (upper_columns (z i)).symm)
  have resp := transport (fun i => upper (z i)) (fun i => restricted (z i))
    (a := a) (b := b) h.size h.rows cols ha hb
  apply (resp.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  rw [← reachable]
  cases transporter (upper (z i)) (restricted (z i)) (a i) (b i) with
  | none => exact (Image.bit_false (by simp)).symm
  | some t => exact (Image.bit_true rfl).symm

end Data

end GI.RAM.First.Quartic.LowerOps
