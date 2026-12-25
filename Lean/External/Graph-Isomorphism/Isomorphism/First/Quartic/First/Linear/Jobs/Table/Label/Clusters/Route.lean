module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Align

@[expose] public section

/-!
# Routing aligned cluster pairs

The absence flag is read before any local request is served.
On success the raw packet is the tail of this same alignment tape.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

def FibreSolver : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Fibre), Enabled Γ x →
    Permit Γ (fun i => (x i).D) (fun i => (x i).task) →
    RunsAt Γ (fun i => (x i).D) (fun i => (x i).task)

namespace Input

variable (z : Input) (a b : Fin z.p.m)

def matched (h : z.search a b ≠ none) : Fibre :=
  ⟨z,a,((z.search a b).get (Option.isSome_iff_ne_none.mpr h)).rep⟩

theorem align_head :
    (z.align a b).output.headD false = true ↔ z.search a b ≠ none := by
  cases e : z.search a b with
  | none => simp [z.align_failure a b e]
  | some w => simp [z.align_success a b w e]

theorem aligned (h : z.search a b ≠ none) :
    (z.align a b).output = true :: (z.matched a b h).raw.encode :=
  z.align_success a b _ (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm

abbrev cost :=
  z.point.alignmentUnits z.p.x.s * z.p.x.t.measure z.p.x.R ^ z.p.x.r.operation

theorem missing (h : z.search a b = none) :
    z.call a b = Query.charge z.cost (.done none) := by
  unfold call Point.pair
  change transporter z.p.S.base z.point.outer a b = none at h
  rw [h]

theorem found (h : z.search a b ≠ none) :
    z.call a b = Query.charge z.cost (z.matched a b h).task := by
  have e : transporter z.p.S.base z.point.outer a b =
      some ((z.search a b).get (Option.isSome_iff_ne_none.mpr h)) :=
    (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm
  unfold call Point.pair
  rw [e]
  rfl

end Input

theorem pair (solve : FibreSolver) : PairSolver := by
  intro α Γ z k a b ha hb port
  let ok := fun i => (z i).search (a i) (b i) ≠ none
  have h := k.align a b ha hb
  have test : Num Γ (fun i => bit (ok i)) := by
    apply (h.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    have flag := (z i).align_head (a i) (b i)
    split
    · exact (bit_true (flag.mp ‹_›)).symm
    exact (bit_false (mt flag.mpr ‹_›)).symm
  apply Plays.cases test
  · let e := @Subtype.val α ok
    let x := fun i : Subtype ok => (z (e i)).matched (a (e i)) (b (e i)) i.property
    have raw : Word (Γ.reindex e) (fun i => (x i).raw.encode) := by
      apply ((h.reindex e).drop (Num.const _ 1)).congr
      intro i
      dsimp only [Function.comp_apply]
      rw [(z (e i)).aligned _ _ i.property]
      rfl
    have sub : Enabled (Γ.reindex e) x :=
      ⟨k.weaken (e := e) ⟨id,fun _ _ => rfl⟩,ha.reindex e,raw⟩
    have live : Permit (Γ.reindex e) (fun i => (x i).D) (fun i => (x i).task) := by
      apply (port.reindex e).restrict
      intro i q hq
      change q ∈ ((z (e i)).call (a (e i)) (b (e i))).requests _
      rw [(z (e i)).found _ _ i.property]
      exact hq
    apply (solve x sub live).congr
    · intro i
      dsimp only [Function.comp_apply]
      rw [(z (e i)).found _ _ i.property]
      rfl
    intro i
    dsimp only [Function.comp_apply]
    rw [(z (e i)).found _ _ i.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬ ok i)
    have eq (i : {i // ¬ ok i}) : (z (e i)).search (a (e i)) (b (e i)) = none :=
      not_not.mp i.property
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro i
      dsimp only [Function.comp_apply]
      rw [(z (e i)).missing _ _ (eq i)]
      rfl
    intro i
    dsimp only [Function.comp_apply]
    rw [(z (e i)).missing _ _ (eq i)]
    rfl

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

