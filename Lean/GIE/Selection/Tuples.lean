module

public import GIE.Selection.Interior

@[expose] public section

/-! # Distinct interior tuples, with no membership condition in the selected class -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Arrays GIE.Lift GIE.Anchors
open scoped Classical

variable {n b t k : ℕ} {A B : Piece n} {p : Maps n} {x y : Fin n}

def good (A : Piece n) (t k : ℕ) (x : Fin n) :=
  A.interior x ∧ ∃ a : Code n k, ∀ y, A.interior y → dial A y = dial A x →
    (initial A a).domain t y

def chosen (A : Piece n) (t k : ℕ) (x : Fin n) :=
  good A t k x ∧ ∀ y, good A t k y → dial A x ≤ dial A y

/-- The mathematical criterion of Definition A.1, using an embedding
rather than a word over the padded alphabet. -/
def admits (A : Piece n) (t k : ℕ) (x : Fin n) :=
  A.interior x ∧ ∃ r ≤ k, ∃ u : Fin r ↪ Subtype A.interior,
    ∀ y : Subtype A.interior, dial A y = dial A x →
      paired (W A) (localColor A) t (fun z => z ∈ Set.range u) y

theorem unpack (A : Piece n) (a : Code n k) :
    ∃ r ≤ k, ∃ u : Fin r ↪ Subtype A.interior,
      (fun x : Subtype A.interior => support a x.val) = (fun x => x ∈ Set.range u) := by
  let T := {x : Subtype A.interior // support a x.val}
  let f (x : T) := Classical.choose x.property
  have h (x : T) : digit a (f x) = x.val.val.succ := Classical.choose_spec x.property
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.succ_injective _ ((h x).symm.trans ((congrArg (digit a) e).trans (h y)))
  let e := (Fintype.equivFin T).symm
  let u : Fin (Fintype.card T) ↪ Subtype A.interior :=
    ⟨fun z => (e z).val,Subtype.val_injective.comp e.injective⟩
  refine ⟨_,by simpa using Fintype.card_le_of_injective f inj,u,?_⟩
  ext x
  exact ⟨fun hx => ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩,
    fun ⟨z,hz⟩ => hz ▸ (e z).property⟩

theorem pack {r : ℕ} (h : r ≤ k) (u : Fin r ↪ Subtype A.interior) :
    ∃ a : Code n k, (fun x : Subtype A.interior => support a x.val) =
      (fun x => x ∈ Set.range u) := by
  let d (z : Fin k) := if h : z.val < r then (u ⟨z.val,h⟩).val.succ else 0
  refine ⟨finFunctionFinEquiv d,?_⟩
  ext x
  simp only [support,digit,Equiv.symm_apply_apply,Set.mem_range]
  constructor
  · rintro ⟨z,hz⟩
    unfold d at hz
    split at hz
    · next he => exact ⟨⟨z.val,he⟩,Subtype.ext (Fin.succ_injective _ hz)⟩
    · exact (Fin.succ_ne_zero _ hz.symm).elim
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z.val,z.isLt.trans_le h⟩,dite_eq_left z.isLt⟩

theorem good_iff : good A t k x ↔ admits A t k x := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,h⟩
    obtain ⟨r,b,u,w⟩ := unpack A a
    refine ⟨r,b,u,fun y l => ?_⟩
    rw [← w,← interior_domain]
    exact h y y.property l
  · rintro ⟨r,b,u,h⟩
    obtain ⟨a,w⟩ := pack (A := A) b u
    refine ⟨a,fun y v l => (interior_domain A a t ⟨y,v⟩).mpr ?_⟩
    rw [w]
    exact h ⟨y,v⟩ l

end GIE.Selection
