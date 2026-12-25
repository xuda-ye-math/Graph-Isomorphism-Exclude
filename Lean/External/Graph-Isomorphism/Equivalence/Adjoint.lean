module

public import Equivalence.Negative

@[expose] public section

/-!
# Conjugating the generated groups

The change of coordinates is an isomorphism on the full ambient groups.
Both inclusions on the generating sets are needed before restricting it.
-/

noncomputable section

namespace GI.Equivalence.Numbering

open RootPairing GI.Geck
open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.TauCetiBridge.GeckRoots
open scoped Classical

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {τ : Tag}
  [Fintype ι] [P.IsReduced] (d : Numbering τ b)
  (i : Fin τ.rank) {K : Type} [Field K]

def ambient (K : Type) [Field K] : ModGL τ K ≃* ((Index b → K) ≃ₗ[K] Index b → K) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).trans (d.read K).autCongr

theorem ambient_apply (g : ModGL τ K) (v : RootModule τ K) :
    d.ambient K g (d.read K v) = d.read K ((g : Module.End K _) v) := by
  rw [ambient, MulEquiv.trans_apply, LinearEquiv.autCongr_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

@[simp] theorem ambient_x (a : K) : d.ambient K (xUnit τ K i a) = positive (d.node i) a := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨w, rfl⟩ := (d.read K).surjective v
  rw [ambient_apply, coe_xUnit, read_xOp]

@[simp] theorem ambient_y (a : K) : d.ambient K (yUnit τ K i a) = negative (d.node i) a := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨w, rfl⟩ := (d.read K).surjective v
  rw [ambient_apply, coe_yUnit, read_yOp]

theorem image_adjoint (K : Type) [Field K] :
    (adjointGroup τ K).map (d.ambient K).toMonoidHom = Geck.group b K := by
  rw [adjointGroup, MonoidHom.map_closure, Geck.group]
  congr 1
  ext g
  constructor
  · rintro ⟨m, ⟨j, a, h|h⟩, rfl⟩
    · have he : m = xUnit τ K j a := Units.ext (h.trans (coe_xUnit j a).symm)
      exact ⟨_, a, Or.inl (he ▸ d.ambient_x j a)⟩
    · have he : m = yUnit τ K j a := Units.ext (h.trans (coe_yUnit j a).symm)
      exact ⟨_, a, Or.inr (he ▸ d.ambient_y j a)⟩
  · rintro ⟨j, a, rfl|rfl⟩
    · obtain ⟨k, rfl⟩ := d.node.surjective j
      exact ⟨xUnit τ K k a, ⟨k, a, Or.inl (coe_xUnit _ _)⟩, d.ambient_x k a⟩
    · obtain ⟨k, rfl⟩ := d.node.surjective j
      exact ⟨yUnit τ K k a, ⟨k, a, Or.inr (coe_yUnit _ _)⟩, d.ambient_y k a⟩

def adjointEquiv (K : Type) [Field K] : adjointGroup τ K ≃* Geck.group b K :=
  ((d.ambient K).subgroupMap _).trans (MulEquiv.subgroupCongr (d.image_adjoint K))

theorem adjointEquiv_val (g : adjointGroup τ K) :
    (d.adjointEquiv K g).val = d.ambient K g.val := rfl

end GI.Equivalence.Numbering

namespace GI.Equivalence

/-- A central quotient after a change of model supplies the exact epimorphism
required by the local library, including its kernel condition. -/
theorem central_cover {A B T : Type} [Group A] [Group B] [Group T]
    (e : A ≃* B) (w : T ≃* (A ⧸ Subgroup.center A)) :
    ∃ q : B →* T, Function.Surjective q ∧ q.ker ≤ Subgroup.center B := by
  let f := (QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq e.symm)).trans w.symm
  refine ⟨f.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center B)),
    f.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  intro x hx
  exact (QuotientGroup.eq_one_iff x).mp (f.injective (hx.trans (map_one f).symm))

end GI.Equivalence
