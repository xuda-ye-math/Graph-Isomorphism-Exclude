module

public import GIReduce.Bound.LogSquared.Boards.Anchor

@[expose] public section

/-!
# Selecting entire mark orbits without an automorphism enumeration
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

def single (a : Slot F) (h : letters (Atom a) < 9) (x : Atom a) : Point F :=
  atSlot a ((alpha a).lookup {x} (((alpha a).small h _).mpr ⟨x,rfl⟩))

def seed (a : Slot F) (h : letters (Atom a) < 9) := single a h (tag a h)

variable (S : System F H) [DecidableEq I]

variable (p : Point F)

def Same (q : Point F) := ∃ g, marks S g p = q

def action := RightAction.ofPerm (numberedMarks S)

theorem same_marks (q : Point F) :
    Same S p q ↔ ((action S).orbitPartition (⊤ : Subgroup H)).r
      (pointNumber S p) (pointNumber S q) := by
  have key (g : H) :
      (action S).act (pointNumber S p) g = pointNumber S (marks S g⁻¹ p) := by
    change (numberedMarks S g)⁻¹ _ = _
    rw [← map_inv,numberedMarks_apply]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g⁻¹,Subgroup.mem_top _,by rw [key,inv_inv]⟩
  rintro ⟨g,_,he⟩
  rw [key] at he
  exact ⟨g⁻¹,(pointNumber S).injective he⟩

instance (q : Point F) : Decidable (Same S p q) :=
  letI := OrbitLayer.test (action S) S.gens S.full
  decidable_of_iff _ (same_marks S p q).symm

def From (a : Slot F) : Prop := ∀ h : letters (Atom a) < 9, Same S (seed a h) p

def Keep : Prop := From S p (anchor S (place p))

instance : Decidable (Keep S p) := by
  unfold Keep From
  infer_instance

theorem forward (g : H) (hp : Keep S p) : Keep S (marks S g p) := by
  unfold Keep
  rw [slot,stable]
  intro h
  obtain ⟨u,hu⟩ := hp h
  exact ⟨g*u,by rw [map_mul,Equiv.Perm.mul_apply,hu]⟩

theorem invariant (g : H) : Keep S (marks S g p) ↔ Keep S p := by
  refine ⟨fun hp => ?_,forward S p g⟩
  simpa only [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply]
    using forward S _ g⁻¹ hp

theorem natural (h : 9 ≤ letters (Atom (place p))) : Keep S p :=
  fun k => (h.not_gt ((letters_anchor S (place p)) ▸ k)).elim

end GI.LogSquared.Boards
end
