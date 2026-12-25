module

public import GITheory.LogSquared.Classical.PolarClosure
public import GITheory.LogSquared.Classical.PolarOrder

@[expose] public section

/-!
# Elementary rows in the complementary block
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut

variable (P : Plane Q)

omit [Finite F] [Finite W] in
theorem extend_row {u v : P.rest} {g : omegaGroup P.tail}
    (hg : IsRow P.tail u v g) : IsRow Q u.val v.val (extend P g) := by
  intro z
  obtain ⟨x,rfl⟩ := P.surjective z
  have hu (t : P.rest) : polar Q t.val (P.join x) = polar P.tail t x.2 := by
    obtain ⟨ha,hb⟩ := (P.mem_rest _).mp t.property
    change polar Q t.val (x.1.1 • P.u + x.1.2 • P.v + x.2.val) = _
    rw [polar_add_right,polar_add_right,polar_smul_right,polar_smul_right,
      polar_comm Q t.val P.u,polar_comm Q t.val P.v,ha,hb,smul_zero,smul_zero,zero_add,zero_add]
    rfl
  rw [hu,hu]
  change (extend P g).val (x.1.1 • P.u + x.1.2 • P.v + x.2.val) =
    x.1.1 • P.u + x.1.2 • P.v + x.2.val + _ +
      (-(polar P.tail v x.2 + polar P.tail u x.2 * P.tail v)) • u.val
  rw [extend_apply,hg,Submodule.coe_add,Submodule.coe_add,Submodule.coe_smul,
    Submodule.coe_smul,add_assoc,add_assoc]
  abel

omit [Finite F] [Finite W] in
theorem tail_erases {N : Subgroup (omegaGroup Q)} (hn : Erases N) :
    Erases (N.comap (extend P)) := by
  intro D c g hg
  exact hn (outer P D) ⟨c.val.val,outer_mem P D _ c.property⟩ _ (extend_row P hg)

noncomputable def fullExtend : group P.tail →* group Q :=
  ((extendMap P).comp (group P.tail).subtype).codRestrict (group Q)
    (fun g => Levi.transport_mem P (block_mem g.property))

omit [Finite F] in
theorem axes (g : group Q) (hu : g.val P.u = P.u) (hv : g.val P.v = P.v) :
    ∃ b : group P.tail, fullExtend P b = g := by
  let e : group (form P.tail) ≃* group Q :=
    ((transport P.coords).subgroupMap _).trans
      (MulEquiv.subgroupCongr (transport_group P.coords P.value))
  obtain ⟨k,rfl⟩ := e.surjective g
  have he (x : Model F P.rest) : (e k).val (P.coords x) = P.coords (k.val x) := by
    change P.coords (k.val (P.coords.symm (P.coords x))) = _
    rw [P.coords.symm_apply_apply]
  have hl : P.coords (left F P.rest) = P.u := by
    change (1:F) • P.u + (0:F) • P.v + (0:P.rest).val = _
    simp
  have hr : P.coords (right F P.rest) = P.v := by
    change (0:F) • P.u + (1:F) • P.v + (0:P.rest).val = _
    simp
  obtain ⟨b,hb⟩ := Full.fixed_block (R := P.tail) k (P.coords.injective (by rw [← he,hl,hu]))
    (P.coords.injective (by rw [← he,hr,hv]))
  refine ⟨b,?_⟩
  rw [← hb]
  apply Subtype.ext
  rfl

end GI.LogSquared.Classical.Polar
