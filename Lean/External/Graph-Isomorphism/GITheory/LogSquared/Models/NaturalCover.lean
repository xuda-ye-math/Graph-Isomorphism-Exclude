module

public import GITheory.LogSquared.Models.MatrixCover

@[expose] public section

/-!
# The defining field and group associated with any retained model
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open PowerCode
variable [DecidableEq T] {u : List T} {hu : ∀ x, x ∈ u}
    {b : Parameter} [DecidableEq F] [Finite F]

def ScalarModel.matrix {s : CoverTable F} {t : Tag F b.m}
    (h : ScalarModel hu s b t) (he : Eligible b t) :
    MatrixCover T F b.m := by
  cases t with
  | sl => exact linearMatrix _ h.1
  | sp =>
    change b.m = 2*(b.m/2) at he
    exact subgroupMatrix _ h.1 h.2 (by rw [Nat.card_sum,Nat.card_fin]; omega)
  | su => exact subgroupMatrix _ h.1 h.2 (Nat.card_fin _)
  | quad A => exact subgroupMatrix _ h.1 h.2 (Nat.card_fin _)

theorem ScalarModel.cover {s : CoverTable F} {t : Tag F b.m}
    (h : ScalarModel hu s b t) (he : Eligible b t) :
    Nonempty (MatrixCover T F b.m) := ⟨h.matrix he⟩

open GI.LogSquared.Classical.Twist.Data

/-- Use the field order from recognition, followed by the same coordinate
numbering as the matrix test. The two symplectic halves are consecutive. -/
def vectorOrder {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (s : CoverTable F) (e : Fin m ≃ I) : CoverTable (I → F) := by
  let f := fun x : Fin m → F => x ∘ e.symm
  refine ⟨((tuples s.rows m).map f).dedup,?_,List.nodup_dedup _⟩
  intro x
  exact List.mem_dedup.mpr (List.mem_map.mpr
    ⟨x ∘ e,tuples_all s.all m _,funext fun i => congrArg x (e.apply_symm_apply i)⟩)

def ScalarModel.vectorOrder {s : CoverTable F} {t : Tag F b.m}
    (h : ScalarModel hu s b t) (he : Eligible b t) :
    CoverTable ((h.matrix he).I → F) := by
  cases t with
  | sl => exact Models.vectorOrder s (Equiv.refl (Fin b.m))
  | sp => exact Models.vectorOrder s (finSumFinEquiv (m := b.m/2) (n := b.m/2)).symm
  | su => exact Models.vectorOrder s (Equiv.refl (Fin b.m))
  | quad _ => exact Models.vectorOrder s (Equiv.refl (Fin b.m))

/-- The weight uses the full field of matrix entries. The action on the
compared module is not required to be the natural representation. -/
structure NaturalCover (T : Type) [Group T] (p w : ℕ) where
  field : Type
  [ops : Field field]
  [finite : Fintype field]
  [eq : DecidableEq field]
  characteristic : CharP field p
  dimension : ℕ
  cost : dimension * Nat.clog 2 (Nat.card field) = w
  sizes : Sizes T field dimension
  cover : MatrixCover T field dimension
  vectors : CoverTable (cover.I → field)

attribute [instance] NaturalCover.ops NaturalCover.finite NaturalCover.eq

def fieldModel [Fintype F] {p a m : ℕ} [Fact p.Prime]
    (hc : Nat.card F = p^a) (hs : Sizes T F m) (D : MatrixCover T F m)
    (v : CoverTable (D.I → F)) :
    NaturalCover T p (m * Nat.clog 2 (p^a)) := by
  have hp : CharP F p := charP_of_card_eq_prime_pow
    (show Fintype.card F = p ^ a by rwa [← Nat.card_eq_fintype_card])
  exact ⟨F,hp,m,by rw [hc],hs,D,v⟩

def Ready.readCover {a : Answer u.length} (h : Ready hu a) :
    NaturalCover T a.1.val.p
      (a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a)) := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  let D := h.2.1.matrix h.1.1
  have hc := PowerCode.size a.1.val.p a.1.val.a
  exact fieldModel hc h.1.2.2 D (h.2.1.vectorOrder h.1.1)

omit [DecidableEq T] [Finite F] in
theorem of_field [Fintype F] {p a m : ℕ} [Fact p.Prime]
    (hc : Nat.card F = p^a) (hs : Sizes T F m) (D : MatrixCover T F m) :
    Nonempty (NaturalCover T p (m * Nat.clog 2 (p^a))) :=
  ⟨fieldModel hc hs D ⟨Finset.univ.toList,fun _ => by simp,Finset.nodup_toList _⟩⟩

theorem Ready.natural {a : Answer u.length} (h : Ready hu a) :
    Nonempty (NaturalCover T a.1.val.p
      (a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a))) := ⟨h.readCover⟩

variable {p w : ℕ}

omit [DecidableEq T] in
theorem NaturalCover.length (D : NaturalCover T p w) :
    D.cover.elements.rows.length ≤ Nat.card T ^ 64 :=
  D.cover.size D.sizes

end GI.LogSquared.Models
