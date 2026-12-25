module

public import GITheory.LogSquared.Models.Scan

@[expose] public section

/-!
# An executable quotient equivalence from the winning comparison
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {G : Type} [Group G] [DecidableEq G] [DecidableEq T] {u : List T}

namespace CoverTable

variable (w : CoverTable G) (hu : ∀ x, x ∈ u)

def decode (hu : ∀ x, x ∈ u) (R : List (T × Central G)) (hr : w.run u = some R) :
    Central G ≃* T :=
  let _ := w.equal
  { toFun := back R
    invFun := read R
    left_inv := by
      obtain ⟨e,he,hb⟩ := identify_sound hu (central_all w.all) hr
      rw [he,hb]
      exact e.apply_symm_apply
    right_inv := by
      obtain ⟨e,he,hb⟩ := identify_sound hu (central_all w.all) hr
      rw [he,hb]
      exact e.symm_apply_apply
    map_mul' := by
      obtain ⟨e,_,hb⟩ := identify_sound hu (central_all w.all) hr
      rw [hb]
      exact map_mul e.symm }

def result (hu : ∀ x, x ∈ u) : Option (Central G ≃* T) :=
  (w.run u).attach.map (fun r => w.decode hu r.val r.property)

theorem result_spec {e : Central G ≃* T} (he : w.result hu = some e) :
    let _ := w.equal
    ∃ R, w.run u = some R ∧ read R = ⇑e.symm ∧ back R = ⇑e ∧
      ∀ g : G, project R g = e (QuotientGroup.mk' _ g) := by
  let _ := w.equal
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨r.val,r.property,rfl,rfl,fun _ => rfl⟩

theorem result_some (h : Checked u w) (hu : ∀ x, x ∈ u) :
    ∃ e, w.result hu = some e := by
  obtain ⟨R,hr,_⟩ := h
  refine ⟨w.decode hu R hr,Option.map_eq_some_iff.mpr ⟨⟨R,hr⟩,?_,rfl⟩⟩
  simp [Option.attach,hr]

end CoverTable

end GI.LogSquared.Models

