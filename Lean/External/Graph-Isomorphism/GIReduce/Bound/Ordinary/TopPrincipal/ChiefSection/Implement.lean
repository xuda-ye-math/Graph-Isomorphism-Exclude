module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.SlotList
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Native
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.SelectLift

@[expose] public section

/-!
# Computing the slot lifts in the prime-field representation

Both the unknown matrix and every test operator are restricted to the
original space. The equations are unchanged. Solving there fixes an
actual matrix, whose unique native interpretation agrees with the
chief-section lift up to a nonzero scalar.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates
open ChiefSection.Action

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : Fin C.n) (g : N.G)

theorem slot_intertwines (T : End N.powerBase.K N.V) :
    Intertwines N.powerBase.representation g (C.slotList i) T ↔
      Intertwines N.action g (C.slotRows i) (T.restrictScalars (ZMod p)) := by
  unfold Intertwines
  rw [C.slotList_span,C.slotRows_iff]
  constructor
  · rintro ⟨ht,hw⟩
    refine ⟨⟨T,ht,rfl⟩,fun x hx => ?_⟩
    rw [← C.slotList_rows i] at hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact LinearMap.ext fun v => LinearMap.congr_fun (hw _ hu) v
  · rintro ⟨⟨U,hu,he⟩,hw⟩
    have eq : U = T := LinearMap.restrictScalars_injective (ZMod p) he
    subst U
    refine ⟨hu,fun x hx => ?_⟩
    have hy : x.restrictScalars (ZMod p) ∈ C.slotRows i := by
      rw [← C.slotList_rows i]
      exact List.mem_map_of_mem hx
    exact LinearMap.ext fun v => LinearMap.congr_fun (hw _ hy) v

def implementation := selected N.action g (C.slotRows i) N.coords.endomorphisms

theorem implementation_spec (ha : 2 ≤ C.nativeDim i) :
    ∃ T : End N.powerBase.K N.V,
      T.restrictScalars (ZMod p) = C.implementation i g ∧ T ≠ 0 ∧
      Intertwines N.powerBase.representation g (C.slotList i) T := by
  have : NeZero (C.nativeDim i) := ⟨by omega⟩
  obtain ⟨x,hx,ht⟩ := (C.nativeAction i ha).has_solution (C.native_injective i) g
    (C.slotList i) (C.slotList_span i)
  have nz : x.restrictScalars (ZMod p) ≠ 0 := fun h => hx (LinearMap.ext fun v =>
    LinearMap.congr_fun h v)
  have h := selected_spec N.action g (C.slotRows i) N.coords.endomorphisms
    ⟨_,nz,(C.slot_intertwines i g x).mp ht⟩
  obtain ⟨T,_,he⟩ := (C.slotRows_iff i _).mp h.2.1
  refine ⟨T,he,?_,(C.slot_intertwines i g T).mpr ?_⟩
  · intro hT
    exact h.1 (he.symm.trans (by rw [hT];rfl))
  · rw [he]
    exact h.2

variable (ha : 2 ≤ C.nativeDim i)

def nativeLift := (C.implementation_spec i g ha).choose

theorem nativeLift_read :
    (C.nativeLift i g ha).restrictScalars (ZMod p) = C.implementation i g :=
  (C.implementation_spec i g ha).choose_spec.1

theorem nativeLift_project (u : (C.upper i).group) :
    ∃ a : N.powerBase.Kˣ, C.nativeLift i u.val ha = (a : N.powerBase.K) •
      C.nativeMap i (Isotropic.lift (C.nativeAction i ha).τ
        (ChiefSection.project (C.lower i).group (C.upper i).group u)) := by
  have : NeZero (C.nativeDim i) := ⟨by omega⟩
  have h := (C.implementation_spec i u.val ha).choose_spec.2
  exact (C.nativeAction i ha).projected_solution (C.native_injective i)
    (C.slotList i) (C.slotList_span i) u _ h.1 h.2

end GI.Vector.Affine.Frame.Chief
