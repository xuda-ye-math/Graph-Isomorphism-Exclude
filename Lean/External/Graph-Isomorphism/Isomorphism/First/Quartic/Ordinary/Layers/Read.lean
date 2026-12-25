module

public import Isomorphism.First.Quartic.Ordinary.Layers.Engine
public import Isomorphism.First.Quartic.Ordinary.Layers.Options
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Correlation
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# First projections of the two stage answers

An early return reads a single projection and compresses it. A late
return first adds the lower slice generators to that projection. Both
formulas preserve the optional answer tag.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Faithful.Layer

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

private theorem component (hx : Given Γ x)
    (a : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (ha : Word Γ (fun i => (x i).answer (some (a i)))) :
    Word Γ (fun i => Pullback.coset (x i).j.cover.group.subtype
      ((a i).project (MonoidHom.fst _ _))) := by
  have raw : Word Γ (fun i => (x i).pair (a i)) := ha.drop (Num.const _ 1)
  exact Pullback.first (fun i => (x i).j.cover.group.subtype) a hx.size
    (Pair.gather hx a raw)

/-- The default pair is used only while computing on the absent branch.
Its projected value is masked by the original tag before returning. -/
private theorem present (hx : Given Γ x) (u : ∀ i, PairedAnswer (x i).j)
    (hu : Word Γ (fun i => (x i).answer (u i))) :
    Word Γ (fun i => (x i).answer (some ((u i).getD ⟨[],1⟩))) := by
  have id := Scan.Table.identity hx.size
  have fallback : Word Γ (fun i => (x i).answer (some ⟨[],1⟩)) :=
    (Word.bit Γ true).append ((Word.bit Γ false).append (Word.append id id))
  apply (hu.iteTop hu fallback).congr
  intro i
  cases u i <;> rfl

private theorem upper_component (hx : Given Γ x)
    (a : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (ha : Word Γ (fun i => (x i).answer (some (a i)))) :
    Word Γ (fun i => Pullback.coset (x i).j.cover.group.subtype
      (Slice.upperShort (j := (x i).j) ((a i).project (MonoidHom.fst _ _)))) := by
  let z := fun i => (a i).project (MonoidHom.fst _ _)
  have h := component hx a ha
  have hz : Word Γ (fun i => (x i).j.encodeReply (some (z i))) :=
    ((Word.bit Γ true).append h).congr (fun _ => rfl)
  exact Pair.reduced hx z hz

private theorem enlarged_component (hx : Given Γ x) (B : ∀ i, Slice (x i).j.base)
    (hB : Word Γ (fun i => (B i).generatorBits))
    (a : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (ha : Word Γ (fun i => (x i).answer (some (a i)))) :
    Word Γ (fun i => Pullback.coset (x i).j.cover.group.subtype
      (Adjust.enlarge (B i).gens ((a i).project (MonoidHom.fst _ _)))) := by
  let l : ∀ i, List (x i).j.cover.group := fun i => (B i).gens
  let p : ∀ i, GeneratorCoset (x i).j.cover.group :=
    fun i => (a i).project (MonoidHom.fst _ _)
  let ρ := fun i => (x i).j.cover.group.subtype
  have hl : PermList Γ (fun i => (l i).map (ρ i)) := hB
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => (x i).j.cover.group.subtype) p hx.size
    (component hx a ha)
  have h : PermList Γ (fun i => ((p i).generators ++ l i).map (ρ i)) := by
    apply Word.congr (hg.append hl)
    intro i
    simp only [List.map_append]
    rfl
  exact Word.append h hr

set_option maxHeartbeats 500000 in
theorem first (hx : Given Γ x) (u : ∀ i, PairedAnswer (x i).j)
    (hu : Word Γ (fun i => (x i).answer (u i))) :
    Word Γ (fun i => (x i).j.encodeReply (readFirst (x i).j (u i))) := by
  let a := fun i => (u i).getD ⟨[],1⟩
  have h := upper_component hx a (present hx u hu)
  apply (hu.iteTop ((Word.bit Γ true).append h) (Word.bit Γ false)).congr
  intro i
  dsimp only [a]
  cases u i <;> rfl

set_option maxHeartbeats 500000 in
theorem lifted (hx : Given Γ x) (B : ∀ i, Slice (x i).j.base)
    (hB : Word Γ (fun i => (B i).generatorBits))
    (u : ∀ i, PairedAnswer (x i).j) (hu : Word Γ (fun i => (x i).answer (u i))) :
    Word Γ (fun i => (x i).j.encodeReply (raisePairs (x i).j (B i) (u i))) := by
  let ρ := fun i => (x i).j.cover.group.subtype
  let k := fun i (a : GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group)) =>
    Adjust.enlarge (B i).gens (a.project (MonoidHom.fst _ _))
  have h : Word Γ (fun i => (x i).j.encodeReply ((u i).map (k i))) := by
    let a := fun i => (u i).getD ⟨[],1⟩
    have t := enlarged_component hx B hB a (present hx u hu)
    apply (hu.iteTop ((Word.bit Γ true).append t) (Word.bit Γ false)).congr
    intro i
    dsimp only [a]
    cases u i <;> rfl
  exact QuarticProjection.Cyclic.shorten ρ
    (fun i => (x i).j.cover.group.subtype_injective)
    (fun i => Tables.Fibers.member (x i).j.numbered)
    (fun i => Tables.Fibers.member_spec (x i).j.numbered)
    (fun i => (u i).map (k i)) hx.size h

theorem Input.read_answer (x : Input) (z : x.sample.t.Pairs) :
    x.answer (singleRead x.j x.hd z) = x.sample.pairs z := by
  cases z with
  | mk a n =>
    cases a with
    | none => rfl
    | some q =>
      let e := Tables.Pair.base x.j.cover.group
      let r := e.prodMap e
      change (Rows.code x.j.degree).option.put
        (some (((q.generators.map r).map (Rows.data x.j.cover.group.subtype)),
          Rows.data x.j.cover.group.subtype (r q.rep))) = _
      erw [List.map_map]
      rfl

theorem upper (hx : Given Γ x) (B : ∀ i, Slice (x i).j.base)
    (hB : Word Γ (fun i => (B i).generatorBits))
    (z : ∀ i, (x i).sample.t.Pairs) (hz : Word Γ (fun i => (x i).sample.pairs (z i))) :
    Word Γ (fun i => (x i).j.encodeReply (upperReply (x i).j (x i).hd (z i) (B i))) :=
  lifted hx B hB (fun i => singleRead (x i).j (x i).hd (z i))
    (hz.congr (fun i => ((x i).read_answer (z i)).symm))

end GI.Quartic.OrdinaryRAM.Regular.Layers
