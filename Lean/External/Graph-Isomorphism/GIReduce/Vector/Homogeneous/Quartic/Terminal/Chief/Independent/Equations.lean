module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Scalars

@[expose] public section

/-!
# From the displayed rows to all matrix factors

The prime-field equations extend by linearity to the spans of the two
ordered lists. Their spans are exactly the restrictions of the embedded
matrix algebras of the refined decomposition.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    (w : Route C.activePerm)

omit [DecidableEq P] in
private theorem extend_rows (g : N.G) (l : List (End (ZMod p) N.V))
    (T : End (ZMod p) N.V) (h : ∀ b ∈ l, T*b = N.action.onEnd.act g b * T)
    (b : End (ZMod p) N.V) (hb : b ∈ rowSpan (ZMod p) l) :
    T*b = N.action.onEnd.act g b * T := by
  induction hb using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [mul_zero,map_zero,zero_mul]
  | add x y _ _ hx hy => rw [mul_add,map_add,add_mul,hx,hy]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,smul_mul_assoc,hx]

theorem independent_native (A : End N.powerBase.K N.V) :
    C.independentEquations w (A.restrictScalars (ZMod p)) ↔
      (w.extend C.otherSlots).Solves C.refinement.system A := by
  erw [w.solves_extend (J := C.otherSlots) C.refinement.system A]
  constructor
  · intro h
    constructor
    · intro x b hb
      have hr := (C.activeAlgebra_iff (w.source x) _).mpr ⟨b,hb,rfl⟩
      have he := extend_rows (w.letter x) _ _ (h.active x) _ hr
      exact LinearMap.ext fun v => LinearMap.congr_fun he v
    intro j b hb
    have hr := (C.slotRows_iff j.val _).mpr ⟨b,hb,rfl⟩
    have he := extend_rows 1 _ (A.restrictScalars (ZMod p))
      (fun t ht => by rw [N.action.onEnd.act_one]; exact h.other j t ht) _ hr
    rw [N.action.onEnd.act_one] at he
    exact LinearMap.ext fun v => LinearMap.congr_fun he v
  rintro ⟨ha,ho⟩
  refine ⟨C.native_scalar_rows A,?_,?_⟩
  · intro x b hb
    obtain ⟨v,hv,rfl⟩ := (C.activeAlgebra_iff (w.source x) b).mp (row_mem hb)
    exact LinearMap.ext fun t => LinearMap.congr_fun (ha x v hv) t
  intro j b hb
  obtain ⟨v,hv,rfl⟩ := (C.slotRows_iff j.val b).mp (row_mem hb)
  exact LinearMap.ext fun t => LinearMap.congr_fun (ho j v hv) t

end GI.Vector.Affine.Frame.Chief

