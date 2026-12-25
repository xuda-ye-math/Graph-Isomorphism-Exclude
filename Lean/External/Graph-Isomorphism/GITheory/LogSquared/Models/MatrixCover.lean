module

public import GITheory.LogSquared.Models.Alternatives

@[expose] public section

/-!
# A listed matrix group with a scalar kernel on the selected simple quotient
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Simple.ClassicalBridge

structure MatrixCover (T F : Type) [Group T] [Field F] (m : ℕ) where
  I : Type
  [finiteI : Fintype I]
  [eqI : DecidableEq I]
  dimension : Nat.card I = m
  G : Type
  [groupG : Group G]
  [eqG : DecidableEq G]
  elements : CoverTable G
  matrix : G →* GL I F
  faithful : Function.Injective matrix
  project : G →* T
  onto : Function.Surjective project
  central : project.ker = Subgroup.center G
  scalar : ∀ g ∈ project.ker, ∃ c : F, Matrix.scalar I c = (matrix g).val

attribute [instance] MatrixCover.finiteI MatrixCover.eqI MatrixCover.groupG MatrixCover.eqG

variable {m : ℕ}

theorem MatrixCover.size [Finite F] (D : MatrixCover T F m) (h : Sizes T F m) :
    D.elements.rows.length ≤ Nat.card T ^ 64 := by
  let _ := Fintype.ofList D.elements.rows D.elements.all
  have hb := Nat.card_le_card_of_injective (fun g : D.G => (D.matrix g).val)
    (fun _ _ he => D.faithful (Units.ext he))
  rw [D.elements.length]
  rw [Matrix.card_matrix,D.dimension] at hb
  exact hb.trans h.matrices

variable [DecidableEq T] {u : List T} {hu : ∀ x, x ∈ u}
    {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (GL I F)}
    [DecidableEq F]

section
variable {G : Type} [Group G] [DecidableEq G] {w : CoverTable G}

def Decoded.winner (h : Decoded hu w) : Central G ≃* T :=
  (w.result hu).get (Option.isSome_iff_exists.mpr h)

def Decoded.readout (h : Decoded hu w) : G →* T :=
  h.winner.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G))

theorem Decoded.onto (h : Decoded hu w) : Function.Surjective h.readout :=
  h.winner.surjective.comp (QuotientGroup.mk'_surjective _)

theorem Decoded.central (h : Decoded hu w) : h.readout.ker = Subgroup.center G := by
  ext g
  change h.winner (QuotientGroup.mk' _ g) = 1 ↔ _
  rw [← map_one h.winner, h.winner.injective.eq_iff]
  exact QuotientGroup.eq_one_iff g

theorem Decoded.lookup (h : Decoded hu w) :
    let _ := w.equal
    ∃ R, w.run u = some R ∧ ∀ g, project R g = h.readout g := by
  let _ := w.equal
  obtain ⟨R,hr,_,_,he⟩ := w.result_spec hu (e := h.winner) (Option.some_get _).symm
  exact ⟨R,hr,he⟩

end

def subgroupMatrix (w : CoverTable H) (hd : Decoded hu w)
    (hc : ScalarCenter H) (hm : Nat.card I = m) : MatrixCover T F m := by
  refine ⟨I,hm,H,w,H.subtype,H.subtype_injective,hd.readout,hd.onto,hd.central,?_⟩
  intro g hg
  rw [hd.central,← hc] at hg
  obtain ⟨c,he⟩ := (show g.val ∈ scalars I F from hg)
  exact ⟨c.val,congrArg Units.val he⟩

def linearMatrix (w : CoverTable SL(m,F)) (hd : Decoded hu w) :
    MatrixCover T F m := by
  refine ⟨Fin m,Nat.card_fin _,SL(m,F),w,SpecialLinearGroup.toGL,
    SpecialLinearGroup.toGL_injective,hd.readout,hd.onto,hd.central,?_⟩
  intro g hg
  rw [hd.central,Matrix.SpecialLinearGroup.mem_center_iff] at hg
  obtain ⟨c,_,he⟩ := hg
  exact ⟨c,he⟩

theorem subgroup_cover (w : CoverTable H) (hd : Decoded hu w)
    (hc : ScalarCenter H) (hm : Nat.card I = m) : Nonempty (MatrixCover T F m) :=
  ⟨subgroupMatrix w hd hc hm⟩

theorem linear_cover (w : CoverTable SL(m,F)) (hd : Decoded hu w) :
    Nonempty (MatrixCover T F m) :=
  ⟨linearMatrix w hd⟩

end GI.LogSquared.Models
