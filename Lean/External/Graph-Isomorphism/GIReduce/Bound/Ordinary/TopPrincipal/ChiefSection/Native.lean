module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Extract
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.NativeSystem

@[expose] public section

/-!
# Active factors in the native chief decomposition

The ambient projective action of each section is precisely the
one used in the simultaneous tensor coordinates.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates.ChiefSection GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : Fin C.n) (ha : 2 ≤ C.nativeDim i)

include ha in
theorem native_action_exists :
    ∃ S : Action N.powerBase.representation (C.lower i).group (C.upper i).group
      (C.nativeMap i), S.σ = C.nativeMotion i := by
  have := C.nontrivial
  obtain ⟨_,⟨e⟩⟩ := C.native_matrix i.castSucc
  exact extract_for (C.step i) ha (C.nativeMotion i) N.powerBase.representation e
    (C.nativeMap i) (C.native_injective i) (C.native_range i) (fun g => C.native_realizes g i)

noncomputable def nativeAction :
    Action N.powerBase.representation (C.lower i).group (C.upper i).group (C.nativeMap i) :=
  (C.native_action_exists i ha).choose

theorem nativeAction_motion : (C.nativeAction i ha).σ = C.nativeMotion i :=
  (C.native_action_exists i ha).choose_spec

end GI.Vector.Affine.Frame.Chief
