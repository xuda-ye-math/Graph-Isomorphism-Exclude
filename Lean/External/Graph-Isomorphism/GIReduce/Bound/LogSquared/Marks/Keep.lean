module

public import GIReduce.Bound.LogSquared.Marks.Anchor

@[expose] public section

/-!
# Restricting marks without changing the position action

All natural letters survive. A regular position retains the marks
reachable from the one selected tag of its orbit. Membership uses
an orbit computation on the original numbered mark set.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

variable (a : F.Active b) (p : F.Mark b)

def single (h : letters (F.Atom a.val) < 9) (x : F.Atom a.val) : F.Mark b :=
  ⟨a,(F.alphabet a.val).lookup {x} (((F.alphabet a.val).small h _).mpr ⟨x,rfl⟩)⟩

def seed (h : letters (F.Atom a.val) < 9) := single F b a h (tag F a.val h)

def Same (q : F.Mark b) := ∃ g, F.marked b g p = q

def marks := RightAction.ofPerm (F.numberedMarks b)

theorem same_marks (q : F.Mark b) :
    Same F b p q ↔ ((marks F b).orbitPartition (⊤ : Subgroup j.cover.group)).r
      (F.markNumber b p) (F.markNumber b q) := by
  have key (g : j.cover.group) :
      (marks F b).act (F.markNumber b p) g =
        F.markNumber b (F.marked b g⁻¹ p) := by
    change (F.numberedMarks b g)⁻¹ _ = _
    rw [← map_inv,F.numberedMarks_apply]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g⁻¹,Subgroup.mem_top _,by rw [key,inv_inv]⟩
  rintro ⟨g,_,he⟩
  rw [key] at he
  exact ⟨g⁻¹,(F.markNumber b).injective he⟩

instance (q : F.Mark b) : Decidable (Same F b p q) :=
  letI := OrbitLayer.test (marks F b) j.cover.generators j.cover.generated
  decidable_of_iff _ (same_marks F b p q).symm

def Keep : Prop := ∀ h : letters (F.Atom (anchor F b p.1).val) < 9,
  Same F b (seed F b (anchor F b p.1) h) p

instance : Decidable (Keep F b p) := by
  unfold Keep
  infer_instance

theorem forward (g : j.cover.group) (hp : Keep F b p) :
    Keep F b (F.marked b g p) := by
  unfold Keep
  rw [F.marked_slot,stable]
  intro h
  obtain ⟨u,hu⟩ := hp h
  exact ⟨g*u,by rw [map_mul,Equiv.Perm.mul_apply,hu]⟩

theorem invariant (g : j.cover.group) :
    Keep F b (F.marked b g p) ↔ Keep F b p := by
  refine ⟨fun hp => ?_,forward F b p g⟩
  simpa only [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply]
    using forward F b _ g⁻¹ hp

theorem natural (h : 9 ≤ letters (F.Atom p.1.val)) : Keep F b p :=
  fun k => (h.not_gt ((letters_anchor F b p.1) ▸ k)).elim

end GI.LogSquared.Marks
end
