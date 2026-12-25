module

public import GIMachine.Quartic.Affine.Principal.Tape
public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Applying an assembly outcome to a restriction record

On a packed answer the record is already final. A strict answer
contains its own projection record on the current child. The original
spanning rows are evaluated through both maps before the next query.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

namespace Chain

section One

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : M.NormalNode}

def stay : M.Outcome K a R → Prop
  | .packed _ => True
  | .restrict _ => False

def applyOutcome (r : M.Restriction) :
    r.child.Outcome r.child.initial a R → M.Restriction
  | .packed _ => r
  | .restrict s => r.comp s.toRestriction

omit [DecidableEq P] in
theorem stay_bit {m : ℕ} (u : M.G →* Perm m) (z : M.Outcome K a R) :
    entry (Collect.outcome u z) 0 = bit (stay z) := by
  cases z with
  | packed _ => exact (bit_true trivial).symm
  | restrict _ => exact (bit_false (fun h : False => h)).symm

theorem unchanged (r : M.Restriction) (z : r.child.Outcome r.child.initial a R)
    (h : stay z) : applyOutcome r z = r := by
  cases z with
  | packed _ => rfl
  | restrict _ => exact False.elim h

theorem moved (r : M.Restriction) (z : r.child.Outcome r.child.initial a R)
    (h : ¬ stay z) : ∃ s : r.child.StrictRestriction, z = .restrict s := by
  cases z with
  | packed _ => exact False.elim (h trivial)
  | restrict s => exact ⟨s,rfl⟩

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {a R : α → ℕ} (r : ∀ j, (M j).Restriction)
    (z : ∀ j, (r j).child.Outcome (r j).child.initial (a j) (R j))

theorem combine (h : Data Γ u x) (hr : Recorded Γ u r)
    (hz : Word Γ (fun j => Collect.outcome ((u j).comp (r j).embed) (z j))) :
    Word Γ (fun j => record (u j) (applyOutcome (r j) (z j))) := by
  let P := fun j => stay (z j)
  have ht := (entry_num hz (Num.const Γ 0)).congr
    (fun j => stay_bit ((u j).comp (r j).embed) (z j))
  apply cases_word (P := P) ht
  · apply (hr.write.reindex (@Subtype.val α P)).congr
    intro b
    exact congrArg (record (u b.val)) (unchanged (r b.val) (z b.val) b.property).symm
  let e := @Subtype.val α (fun j => ¬ P j)
  choose s hs using fun b : {j // ¬ P j} => moved (r b.val) (z b.val) b.property
  have hchild : Word (Γ.reindex e) (fun b =>
      record ((u (e b)).comp (r (e b)).embed) (s b).toRestriction) := by
    apply ((hz.reindex e).drop (Num.const _ 1)).congr
    intro b
    dsimp only [e,Function.comp_apply]
    rw [hs b]
    rfl
  have hroot := hr.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)
  have hnext := Recorded.read (M := fun b => (r (e b)).child)
    (u := fun b => (u (e b)).comp (r (e b)).embed)
    (r := fun b => (s b).toRestriction) hchild
  apply (Recorded.comp (h.reindex e) hroot hnext).write.congr
  intro b
  dsimp only [e]
  rw [hs b]
  rfl

end Chain
end GI.RAM.First.Quartic.Inflation.Affine.Principal
