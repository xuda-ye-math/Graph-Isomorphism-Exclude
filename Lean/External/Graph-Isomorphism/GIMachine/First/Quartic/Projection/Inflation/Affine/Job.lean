module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows

@[expose] public section

/-!
# The exact ordered frame of a singleton in the vector branch

The ambient representation on the two copies of the source is retained.
The list in the subgroup is the original list with membership proofs.
In particular, the frame uses neither a fresh group ordering nor a
quotient-dependent choice of lifts.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

section Job

variable {d : ℕ} (t : TopQuestion d) (B U : Slice t.J)
    (hb : t.J.cover.denominator ≤ B.group) [v : B.VectorLayer U]
    {i : Fin t.q} {a : GeneratorCoset (Pair t)}
    (e : Site (t.quotient B) (B.passage U v.strict.le) i a)

abbrev moduleFrame :=
  let := ChiefStep.section_normal (B := B.group) (U := U.group)
  Site.boundedFrame t.pairDomain e (B.factor U) (B.enlarge hb).classBound (B.chart U)

abbrev job : GI.Vector.Affine.Job (moduleFrame t B U hb e) :=
  let := ChiefStep.section_normal (B := B.group) (U := U.group)
  Site.boundedJob t.pairDomain e (B.factor U) (B.enlarge hb).classBound
    (B.kernel U v.strict.le) (B.chart U)

abbrev numbered (a : GeneratorCoset (Pair t)) :=
  (Wreath.square t.faithful).comp (listGroup a.generators).subtype

def members (a : GeneratorCoset (Pair t)) := asMembers _ a.generators rfl

theorem members_map (a : GeneratorCoset (Pair t)) :
    (members t a).map (numbered t a) = a.generators.map (Wreath.square t.faithful) := by
  have he : (members t a).map (listGroup a.generators).subtype = a.generators := by
    rw [members,asMembers,List.map_map]
    exact (List.attach_map_val (l := a.generators) (f := id)).trans (List.map_id _)
  exact (List.map_map (l := members t a) (g := Wreath.square t.faithful)
    (f := (listGroup a.generators).subtype)).symm.trans (congrArg _ he)

def input := packet (numbered t a) (job t B U hb e)

theorem input_bound (hl : 2^a.generators.length ≤ Nat.card (Pair t)) :
    (input t B U hb e).length ≤ (t.affineInput+1)^16 := by
  have hm := t.affineInput_min
  have hg : (moduleFrame t B U hb e).gens.length = a.generators.length := by
    change (members t a).length = _
    simp only [members,asMembers,List.length_map,List.length_attach]
  apply packet_bound _ _ (by omega)
  · exact Nat.succ_le_succ (v.small.trans t.affineInput_degree)
  · exact Nat.succ_le_succ t.affineInput_card
  · have h := B.chart_size U
    exact Nat.succ_le_succ ((max_le h.1 h.2).trans t.affineInput_square)
  · rw [hg]
    exact (short_pair t.pairDomain hl).trans (t.affineInput_pair.trans (Nat.le_succ _))

end Job

section Visibility

variable {α : Type} {Γ : Context α} {d : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {i : ∀ a, Fin (t a).q} {p : ∀ a, GeneratorCoset (Pair (t a))}

theorem numbered_gens
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful))) :
    PermList Γ (fun a => (members (t a) (p a)).map (numbered (t a) (p a))) := by
  apply Word.congr hg
  intro a
  exact congrArg (Codec.permutation _).list.put (members_map _ _).symm

theorem gen_count
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful))) :
    Num Γ (fun a => (members (t a) (p a)).length) :=
  Atom.Probe.count (l := fun a => members (t a) (p a))
    (f := fun a => numbered (t a) (p a)) (numbered_gens (t := t) (p := p) hg)

theorem gen_tables (h : Slot Γ t i)
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful))) :
    Scan.Table (Γ.bindFin fun a => (members (t a) (p a)).length)
      (fun z => Wreath.square (t z.1).faithful
        (((members (t z.1) (p z.1)).get z.2).val)) :=
  Atom.Probe.entries (l := fun a => members (t a) (p a))
    (f := fun a => numbered (t a) (p a)) (numbered_gens (t := t) (p := p) hg)
    (h.points.add h.points)

end Visibility
end GI.RAM.First.Quartic.Inflation.Affine
