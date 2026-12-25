module

public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Nonprincipal

@[expose] public section

/-!
# The only continuation needed after the top screening test
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers


private theorem seed_case {X Y : Type} (t : X ⊕ Y) (h : t.isRight = true) :
    ∃ y, t = .inr y := by
  cases t with
  | inl => contradiction
  | inr y => exact ⟨y,rfl⟩

private theorem answer_case {X Y : Type} (t : X ⊕ Y) (h : ¬ t.isRight = true) :
    ∃ x, t = .inl x := by
  cases t with
  | inl x => exact ⟨x,rfl⟩
  | inr => exact (h rfl).elim

namespace Fields

variable {α : Type} {Γ : Formula.Context α}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    {b : α → Problem} (h : Fields Γ T b)

include h

theorem playFirst (good : TableRAM.EnumerationComputes T Timing.work) (hn : ∀ i, (b i).x.origin = none) :
    Plays Γ (fun i => (b i).log) (fun i => (b i).reply) := by
  let t := fun i => ((b i).first (hn i)).out
  apply Plays.cases (Affine.Data.seedFlag t (h.first hn))
  · let e := @Subtype.val α (fun i => (t i).isRight = true)
    choose z hz using fun i => seed_case (t (e i)) i.property
    exact (h.reindex e).playSeed (fun i => hn (e i)) z hz good
  let e := @Subtype.val α (fun i => ¬(t i).isRight = true)
  choose y hy using fun i => answer_case (t (e i)) i.property
  exact (h.reindex e).playHit (fun i => hn (e i)) y hy

/-- The continuation receives the two ordered rows and validity on the
requests that are actually made by the principal program. -/
theorem play (good : TableRAM.EnumerationComputes T Timing.work)
    (next : ∀ {β : Type} (e : β → α) (v : ∀ i, (b (e i)).M.V)
      (hv : ∀ i, (b (e i)).x.origin = some (v i)),
      let pair := fun i => (b (e i)).pair (v i) (hv i)
      let A := fun i => (b (e i)).A (pair i)
      Fields (Γ.reindex e) T (fun i => b (e i)) →
      Word (Γ.reindex e) (fun i => GI.RAM.Quartic.Elimination.row (b (e i)).M.coords.tests
        (pair i).source) →
      Word (Γ.reindex e) (fun i => GI.RAM.Quartic.Elimination.row (b (e i)).M.coords.tests
        (pair i).target) →
      (∀ i, (b (e i)).s.valid (A i)) →
      Plays (Γ.reindex e) (fun i => (b (e i)).s.trace (A i))
        (fun i => Jobs.response (b (e i)).u ((A i).run (b (e i)).s.f))) :
    Plays Γ (fun i => (b i).log) (fun i => (b i).reply) := by
  apply Plays.cases h.data.originFlag
  · let e := @Subtype.val α (fun i => (b i).x.origin.isSome = true)
    choose v hv using fun i => Option.isSome_iff_exists.mp
      (show (b (e i)).x.origin.isSome = true from i.property)
    have hh := h.reindex e
    let A := fun i => (b (e i)).A ((b (e i)).pair (v i) (hv i))
    have valid : ∀ i, (b (e i)).s.valid (A i) := by
      intro i z hz
      apply hh.clean i z
      rw [(b (e i)).linear (v i) (hv i)]
      exact hz
    apply (next e v hv hh (hh.data.originRow v hv) (hh.data.shiftedRow v hv) valid).congr
    · intro i
      unfold Problem.log
      rw [(b (e i)).linear (v i) (hv i)]
      rfl
    intro i
    unfold Problem.reply
    rw [(b (e i)).linear (v i) (hv i)]
    rfl
  let e := @Subtype.val α (fun i => ¬(b i).x.origin.isSome = true)
  apply (h.reindex e).playFirst good
  intro i
  exact Option.not_isSome_iff_eq_none.mp i.property

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
