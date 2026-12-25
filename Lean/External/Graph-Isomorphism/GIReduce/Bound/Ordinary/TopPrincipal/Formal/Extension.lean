module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Fill
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Lines
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Wreath

@[expose] public section

/-!
# Projective extension from local transition data

Small slots are identified with the nonletter rows. Other slots are
fixed by the formal action and read their local operators from the
retained letters. A separate invariant set of fixed lines allows the
actual action to permute its abelian factors arbitrarily.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Position.Batches.Mixed PiTensorProduct Equiv
open scoped TensorProduct

variable {G X ι I : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]

structure Slots (F : Type) [Field F] (Y : Layout G X ι)
    (W : I → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] where
  U : ι → Type
  [add : ∀ j, AddCommGroup (U j)]
  [module : ∀ j, Module F (U j)]
  localAction : ∀ j, Normalized F (Y.locals j) (U j)
  small : I → Prop
  [dec : DecidablePred small]
  rows : Subtype small ≃ Y.LocalRow
  frame : ∀ x : Subtype small, W x.val ≃ₗ[F] Y.Small U (rows x)
  pinned : ∀ x, ¬small x → Normalized F Y.ambient (W x)
  fixes : ∀ g, Y.LocalOnly g → ∀ x (h : ¬small x) v, (pinned x h).act g v = v

attribute [instance] Slots.add Slots.module Slots.dec

namespace Slots

variable {F : Type} [Field F] {Y : Layout G X ι} {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] (D : Slots F Y W)

def moving := (Y.smallMotion D.localAction).relabel D.rows D.frame

def extension : TensorMotion F W Y.ambient :=
  TensorMotion.fill D.small D.moving D.pinned

def read (v : ∀ x, W x) : ∀ x, Y.Small D.U x :=
  TensorMotion.sectionAt D.rows D.frame (fun x => v x.val)

theorem extension_small (g : Y.ambient) (v : ∀ x, W x) (x : Subtype D.small) :
    D.frame x (D.extension.move g v x.val) =
      (Y.smallMotion D.localAction).move g (D.read v) (D.rows x) := by
  have he := TensorMotion.fill_moving D.small D.moving D.pinned g v
  have hf := (Y.smallMotion D.localAction).relabel_move D.rows D.frame g
    (fun x => v x.val)
  rw [← TensorMotion.sectionAt_e D.rows D.frame
    (fun y => D.extension.move g v y.val) x]
  unfold extension
  rw [he]
  exact congrFun hf _

theorem extension_pinned (g : Y.ambient) (v : ∀ x, W x) (x : I) (hx : ¬D.small x) :
    D.extension.move g v x = (D.pinned x hx).act g (v x) :=
  TensorMotion.fill_pinned D.small D.moving D.pinned g v x hx

theorem fixed_index (g : Y.ambient) (x : I) (hx : ¬D.small x) :
    D.extension.π g x = x :=
  Perm.ofSubtype_apply_of_not_mem (D.moving.π g) hx

theorem disjoint {J K : Finset X} (hd : Disjoint J K)
    {g h : Y.ambient} (hg : g ∈ Y.batch J) (hlg : Y.LocalOnly g)
    (hh : h ∈ Y.batch K) (hlh : Y.LocalOnly h) (z : ⨂[F] x, W x) :
    D.extension.operator g (D.extension.operator h z) =
      D.extension.operator h (D.extension.operator g z) := by
  have hm : ∀ v, D.moving.move g (D.moving.move h v) = D.moving.move h (D.moving.move g v) := by
    apply (Y.smallMotion D.localAction).relabel_commute
    apply TensorMotion.commute_idle
    intro x
    by_cases h₁ : x.val ∈ J
    · have h₂ := Finset.disjoint_left.mp hd h₁
      exact Or.inr ⟨Subtype.ext ((GI.Position.Batches.within_iff Y.action _ _).mp hh _ h₂).1,
        Y.small_idle D.localAction hh x h₂⟩
    exact Or.inl ⟨Subtype.ext ((GI.Position.Batches.within_iff Y.action _ _).mp hg _ h₁).1,
      Y.small_idle D.localAction hg x h₁⟩
  refine D.extension.commute (TensorMotion.fill_commute D.small D.moving D.pinned hm ?_) z
  intro x hx v
  rw [D.fixes _ hlg,D.fixes _ hlh,D.fixes _ hlh,D.fixes _ hlg]

/-- Local comparisons only. There is no global action of the ambient
group among these hypotheses. -/
def Matches (lines : I → Prop) (g : Y.ambient) (σ : Perm I)
    (f : ∀ x, W (σ x) ≃ₗ[F] W x) : Prop :=
  (∀ x, lines x → lines (σ x)) ∧
  (∀ x : Subtype D.small, ∃ c : Fˣ, ∀ v : ∀ i, W i,
    D.frame x (f x.val (v (σ x.val))) =
      (c : F) • (Y.smallMotion D.localAction).move g (D.read v) (D.rows x)) ∧
  (∀ x (hx : ¬D.small x), ¬lines x → ∃ c : Fˣ, ∀ v : ∀ i, W i,
    f x (v (σ x)) = (c : F) • (D.pinned x hx).act g (v x))

variable [Fintype I] (lines : I → Prop) [DecidablePred lines]
    (e : ∀ x, lines x → W x ≃ₗ[F] F) (hl : ∀ x, lines x → ¬D.small x)

include e hl in
theorem factor (g : Y.ambient) (σ : Perm I) (f : ∀ x, W (σ x) ≃ₗ[F] W x)
    (hf : D.Matches lines g σ f) :
    ∃ c : Fˣ, ∀ z, permute F W σ f z = (c : F) • D.extension.operator g z := by
  apply D.extension.rescale_lines lines e g σ f hf.1
  · intro x hx
    rwa [D.fixed_index g x (hl x hx)]
  intro x hx
  by_cases hs : D.small x
  · obtain ⟨c,hc⟩ := hf.2.1 ⟨x,hs⟩
    refine ⟨c,fun v => (D.frame ⟨x,hs⟩).injective ?_⟩
    rw [map_smul]
    exact (hc v).trans (congrArg (fun u => (c : F) • u)
      (D.extension_small g v ⟨x,hs⟩).symm)
  obtain ⟨c,hc⟩ := hf.2.2 x hs hx
  exact ⟨c,fun v => by rw [D.extension_pinned g v x hs,hc]⟩

end Slots
end GI.Vector.Coordinates
