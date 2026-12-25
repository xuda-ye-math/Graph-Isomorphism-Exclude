module

public import GIReduce.Bound.LogSquared.Marks.Size

@[expose] public section

/-!
# Numbering the restricted action

The complete mark list is filtered before numbering. Projection
to the active position is still onto, including in the empty case.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

abbrev Point := {p : F.Mark b // Keep F b p}

def elements : List (Point F b) :=
  (F.markList b).filterMap fun p => if h : Keep F b p then some ⟨p,h⟩ else none

theorem mem (p : Point F b) : p ∈ elements F b :=
  List.mem_filterMap.mpr ⟨p.val,F.mem_markList b p.val,dite_eq_left p.property⟩

def count := (elements F b).dedup.length

def index : Point F b ≃ Fin (count F b) := rank _ (mem F b)

def tuple : (Σ a, Fiber F b a) ≃ Point F b where
  toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem size (main : GI.CFSG) : count F b ≤ span d * F.positionCount b := by
  have ht := Nat.card_congr ((tuple F b).trans (index F b))
  rw [Nat.card_fin,Nat.card_sigma] at ht
  rw [← ht,F.positionCount_eq,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun a _ => bound F b a main)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

def restrict : j.cover.group →* Equiv.Perm (Point F b) :=
  MonoidHom.mk' (fun g => (F.marked b g).subtypePerm
    (p := Keep F b) (fun p => invariant F b p g))
    (fun g t => Equiv.ext fun x => Subtype.ext (F.shift_mul b g t x.val))

def action : j.cover.group →* Equiv.Perm (Fin (count F b)) :=
  (index F b).permCongrHom.toMonoidHom.comp (restrict F b)

theorem apply_index (g : j.cover.group) (p : Point F b) :
    action F b g (index F b p) = index F b (restrict F b g p) :=
  congrArg (index F b ∘ restrict F b g) ((index F b).symm_apply_apply p)

theorem kernel : (action F b).ker = (F.marked b).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,action,MonoidHom.comp_apply]
  refine (map_eq_one_iff _ (index F b).permCongrHom.injective).trans ?_
  constructor
  · intro h
    apply all_fixed F b g
    exact fun p hp => congrArg (fun u : Equiv.Perm (Point F b) => (u ⟨p,hp⟩).val) h
  intro h
  apply Equiv.ext
  exact fun p => Subtype.ext (congrArg (fun u : Equiv.Perm (F.Mark b) => u p.val) h)

theorem classBound : GammaHat d (action F b).range := by
  have hk : j.cover.denominator ≤ (action F b).rangeRestrict.ker := by
    intro g hg
    exact Subtype.ext (MonoidHom.mem_ker.mp ((kernel F b).ge (F.marked_full b hg)))
  apply GammaHat.of_surjective
    (j.cover.descend (action F b).rangeRestrict hk) _ j.classBound
  intro y
  obtain ⟨g,hg⟩ := (action F b).rangeRestrict_surjective y
  exact ⟨j.cover.project g,hg⟩

end GI.LogSquared.Marks
end
