module

public import GIReduce.LogSquared.Coordinates.FrameSum

@[expose] public section

/-! # Recover conjugation from the actual action without determining its scalar -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose Module PiTensorProduct
open scoped TensorProduct

variable {F I G : Type} [Field F] [Group G] [DecidableEq I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (g : G)

omit [DecidableEq I] in
theorem identify_unique (x y : I) (h : M.π g x = y)
    (f : V x ≃ₗ[F] V y) (hf : ∀ v, f (M.move g v x) = v y) :
    f = M.identify g x y h := by
  classical
  apply LinearEquiv.ext
  intro z
  obtain ⟨v,hv⟩ := M.move_surjective g (Function.update (fun i => (0 : V i)) x z)
  have e : M.move g v x = z := (congrFun hv x).trans (Function.update_self ..)
  rw [← e, hf, TensorMotion.identify_apply]

variable [Fintype I] {w : I → ℕ} (B : ∀ i, Basis (Fin (w i)) F (V i))

theorem contraction (x y : I) (h : M.π g x = y)
    (f : V x ≃ₗ[F] V y) (hf : ∀ v, f (M.move g v x) = v y)
    (T : (⨂[F] i, V i) ≃ₗ[F] (⨂[F] i, V i))
    (ht : ∃ c : Fˣ, ∀ v, T v = (c : F) • M.operator g v)
    (j k : Fin (w x)) (r s : Fin (w y)) (v : ∀ i, Fin (w i))
    {m : ℕ} (e : (∀ i, Fin (w i)) ≃ Fin m) :
    (∑ u, summand B T x y j k r s v (e.symm u)) =
      conjugated (B x) (B y) f j k r s := by
  rw [sum_columns,by_action M g x y h _ T ht,slot_digit,identify_unique M g x y h f hf]
  rfl

end GI.LogSquared.Coordinates.FrameScale
end
