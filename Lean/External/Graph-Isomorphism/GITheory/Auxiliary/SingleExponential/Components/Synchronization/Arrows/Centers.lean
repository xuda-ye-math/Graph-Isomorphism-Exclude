module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Kronecker

@[expose] public section

/-!
# Semilinear center spaces and their induced `Motion`
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.Projection
open GI.FiniteAlgebra GI.Position.Batches Module Matrix MulOpposite
open scoped Kronecker

/-! ## Section 2: Semilinear center spaces and their induced `Motion` -/

section CenterSpaces

/-- Semilinear equivalence along a ring isomorphism `e : K ≃+* L`. -/
structure SemilinearEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] where
  toAddEquiv : V ≃+ W
  map_smul' : ∀ (r : K) (v : V), toAddEquiv (r • v) = e r • toAddEquiv v

namespace SemilinearEquiv

variable {K L M : Type*} [Field K] [Field L] [Field M]
variable {e : K ≃+* L} {e' : L ≃+* M}
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module M W]

instance : CoeFun (SemilinearEquiv e U V) (fun _ => U → V) :=
  ⟨fun f => f.toAddEquiv⟩

@[simp] theorem map_add (f : SemilinearEquiv e U V) (x y : U) :
    f (x + y) = f x + f y := f.toAddEquiv.map_add x y

@[simp] theorem map_zero (f : SemilinearEquiv e U V) :
    f 0 = 0 := f.toAddEquiv.map_zero

@[simp] theorem map_sub (f : SemilinearEquiv e U V) (x y : U) :
    f (x - y) = f x - f y := f.toAddEquiv.map_sub x y

@[simp] theorem map_sum {ι : Type*} (f : SemilinearEquiv e U V) (s : Finset ι) (g : ι → U) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := _root_.map_sum f.toAddEquiv g s

@[simp] theorem map_smul (f : SemilinearEquiv e U V) (r : K) (u : U) :
    f (r • u) = e r • f u := f.map_smul' r u

def symm (f : SemilinearEquiv e U V) : SemilinearEquiv e.symm V U where
  toAddEquiv := f.toAddEquiv.symm
  map_smul' r v := by
    apply f.toAddEquiv.injective
    change f (f.toAddEquiv.symm (r • v)) = f (e.symm r • f.toAddEquiv.symm v)
    rw [f.map_smul, e.apply_symm_apply]
    rw [f.toAddEquiv.apply_symm_apply, f.toAddEquiv.apply_symm_apply]

@[simp] theorem apply_symm_apply (f : SemilinearEquiv e U V) (v : V) :
    f (f.symm v) = v := f.toAddEquiv.apply_symm_apply v

@[simp] theorem symm_apply_apply (f : SemilinearEquiv e U V) (u : U) :
    f.symm (f u) = u := f.toAddEquiv.symm_apply_apply u

def trans (f : SemilinearEquiv e U V) (g : SemilinearEquiv e' V W) :
    SemilinearEquiv (e.trans e') U W where
  toAddEquiv := f.toAddEquiv.trans g.toAddEquiv
  map_smul' r u := by
    change g (f (r • u)) = e' (e r) • g (f u)
    rw [f.map_smul, g.map_smul]

def compLinearRight {U' : Type*} [AddCommGroup U'] [Module K U']
    (f : SemilinearEquiv e U V) (g : U' ≃ₗ[K] U) : SemilinearEquiv e U' V where
  toAddEquiv := g.toAddEquiv.trans f.toAddEquiv
  map_smul' r u := by
    change f (g (r • u)) = e r • f (g u)
    rw [LinearEquiv.map_smul, f.map_smul]

def compLinearLeft {V' : Type*} [AddCommGroup V'] [Module L V']
    (g : V ≃ₗ[L] V') (f : SemilinearEquiv e U V) : SemilinearEquiv e U V' where
  toAddEquiv := f.toAddEquiv.trans g.toAddEquiv
  map_smul' r u := by
    change g (f (r • u)) = e r • g (f u)
    rw [f.map_smul, LinearEquiv.map_smul]

theorem bijective (f : SemilinearEquiv e U V) : Function.Bijective f :=
  f.toAddEquiv.bijective

theorem injective (f : SemilinearEquiv e U V) : Function.Injective f :=
  f.toAddEquiv.injective

def toEquiv (f : SemilinearEquiv e U V) : U ≃ V :=
  f.toAddEquiv.toEquiv

end SemilinearEquiv

/-- A family of finite-dimensional center vector spaces `P i` over finite extensions
`K i / F`, equipped with genuinely composing field isomorphisms `γ` and chosen
semilinear reference lifts `lift`. -/
structure CenterData (F G I : Type) [Field F] [Group G] [Finite F] where
  ρ : RightAction G I
  K : I → Type
  [field : ∀ i, Field (K i)]
  [algebra : ∀ i, Algebra F (K i)]
  [finK : ∀ i, Finite (K i)]
  P : I → Type
  [add : ∀ i, AddCommGroup (P i)]
  [modK : ∀ i, Module (K i) (P i)]
  [modF : ∀ i, Module F (P i)]
  [tower : ∀ i, IsScalarTower F (K i) (P i)]
  [finP : ∀ i, Finite (P i)]
  pos : ∀ i, 0 < finrank (K i) (P i)
  γ : ∀ {i j g}, ρ.act i g = j → K i ≃ₐ[F] K j
  γ_one : ∀ i x, γ (ρ.act_one i) x = x
  γ_mul : ∀ {i j k g h} (a : ρ.act i g = j) (b : ρ.act j h = k) x,
    γ b (γ a x) = γ (chain a b) x
  lift : ∀ {i j g} (e : ρ.act i g = j), SemilinearEquiv (γ e).toRingEquiv (P i) (P j)

attribute [instance] CenterData.field CenterData.algebra CenterData.finK
  CenterData.add CenterData.modK CenterData.modF CenterData.tower CenterData.finP

namespace CenterData

variable {F G I : Type} [Field F] [Group G] [Finite F] (B : CenterData F G I)

abbrev CornerRing (i : I) := RowEnd (B.K i) (B.P i)

instance cornerAlgebraF (i : I) : Algebra F (B.CornerRing i) :=
  Algebra.compHom (RowEnd (B.K i) (B.P i)) (algebraMap F (B.K i))

instance cornerTower (i : I) : IsScalarTower F (B.K i) (B.CornerRing i) :=
  IsScalarTower.of_algebraMap_smul fun c x =>
    unop_injective (LinearMap.ext fun v => by simp [algebraMap_smul])

instance cornerFinite (i : I) : Finite (B.CornerRing i) :=
  Finite.of_injective (fun f : B.CornerRing i => (f.unop : B.P i → B.P i))
    (fun _ _ h => unop_injective (LinearMap.ext (congrFun h)))

/-- Pullback of a `K j`-linear row endomorphism along `B.lift e`. -/
def pullMap {i j : I} {g : G} (e : B.ρ.act i g = j) (x : B.CornerRing j) : B.CornerRing i :=
  op {
    toFun := fun v => (B.lift e).symm (x.unop (B.lift e v))
    map_add' := fun v w => by simp
    map_smul' := fun r v => by
      change (B.lift e).symm (x.unop (B.lift e (r • v))) = r • (B.lift e).symm (x.unop (B.lift e v))
      rw [(B.lift e).map_smul, map_smul, (B.lift e).symm.map_smul]
      simp }

def pullEquiv {i j : I} {g : G} (e : B.ρ.act i g = j) : B.CornerRing j ≃ₐ[F] B.CornerRing i where
  toFun := B.pullMap e
  invFun y := op {
    toFun := fun w => B.lift e (y.unop ((B.lift e).symm w))
    map_add' := fun w₁ w₂ => by simp
    map_smul' := fun r w => by
      change B.lift e (y.unop ((B.lift e).symm (r • w))) = r • B.lift e (y.unop ((B.lift e).symm w))
      rw [(B.lift e).symm.map_smul, map_smul, (B.lift e).map_smul]
      simp }
  left_inv x := unop_injective (LinearMap.ext fun w => by simp [pullMap])
  right_inv y := unop_injective (LinearMap.ext fun v => by simp [pullMap])
  map_mul' x y := unop_injective (LinearMap.ext fun v => by simp [pullMap])
  map_add' x y := unop_injective (LinearMap.ext fun v => by simp [pullMap])
  commutes' c := unop_injective (LinearMap.ext fun v => by
    change (B.lift e).symm (algebraMap F (B.K j) c • B.lift e v) = algebraMap F (B.K i) c • v
    have hc : algebraMap F (B.K j) c = (B.γ e).toRingEquiv (algebraMap F (B.K i) c) :=
      ((B.γ e).commutes c).symm
    rw [hc, ← (B.lift e).map_smul, (B.lift e).symm_apply_apply])

/-- Defect of composing two chosen reference lifts. -/
def twistEquiv {i j k : I} {g h : G} (p : B.ρ.act i g = j) (q : B.ρ.act j h = k) :
    B.P i ≃ₗ[B.K i] B.P i where
  toFun v := (B.lift (chain p q)).symm (B.lift q (B.lift p v))
  invFun v := (B.lift p).symm ((B.lift q).symm (B.lift (chain p q) v))
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp
  map_smul' r v := by
    change (B.lift (chain p q)).symm (B.lift q (B.lift p (r • v))) =
      r • (B.lift (chain p q)).symm (B.lift q (B.lift p v))
    rw [(B.lift p).map_smul, (B.lift q).map_smul, (B.lift (chain p q)).symm.map_smul]
    have hγ : (B.γ (chain p q)).toRingEquiv.symm
        ((B.γ q).toRingEquiv ((B.γ p).toRingEquiv r)) = r := by
      change (B.γ (chain p q)).symm (B.γ q (B.γ p r)) = r
      rw [B.γ_mul p q r]
      exact (B.γ (chain p q)).symm_apply_apply r
    exact congrArg (· • _) hγ

/-- Identity lift inverse as a `K i`-linear equivalence. -/
def unitEquiv (i : I) : B.P i ≃ₗ[B.K i] B.P i where
  toFun v := (B.lift (B.ρ.act_one i)).symm v
  invFun v := B.lift (B.ρ.act_one i) v
  left_inv v := (B.lift (B.ρ.act_one i)).apply_symm_apply v
  right_inv v := (B.lift (B.ρ.act_one i)).symm_apply_apply v
  map_add' v w := map_add _ v w
  map_smul' r v := by
    change (B.lift (B.ρ.act_one i)).symm (r • v) = r • (B.lift (B.ρ.act_one i)).symm v
    rw [(B.lift (B.ρ.act_one i)).symm.map_smul]
    have hγ : (B.γ (B.ρ.act_one i)).toRingEquiv.symm r = r := by
      change (B.γ (B.ρ.act_one i)).symm r = r
      apply (B.γ (B.ρ.act_one i)).injective
      rw [(B.γ (B.ρ.act_one i)).apply_symm_apply, B.γ_one]
    exact congrArg (· • _) hγ

/-- The canonical `Motion` on `fun i => RowEnd (B.K i) (B.P i)`. -/
def motion : Motion F B.ρ B.CornerRing where
  pull e := B.pullEquiv e
  twist p q := rowUnit (B.twistEquiv p q)
  unit i := rowUnit (B.unitEquiv i)
  pull_comp p q x := unop_injective (LinearMap.ext fun v => by
    simp [pullEquiv, pullMap, twistEquiv, rowUnit])
  cocycle p q r := Units.ext (unop_injective (LinearMap.ext fun v => by
    simp [pullEquiv, pullMap, twistEquiv, rowUnit]
    have hlift : ∀ {i l : I} {g₁ g₂ : G} (_ : g₁ = g₂) (e₁ : B.ρ.act i g₁ = l)
        (e₂ : B.ρ.act i g₂ = l) (w : B.P l), (B.lift e₁).symm w = (B.lift e₂).symm w := by
      rintro _ _ _ _ rfl _ _ _
      rfl
    exact hlift (mul_assoc _ _ _) _ _ _))
  identity i := Units.ext (unop_injective (LinearMap.ext fun v => by
    simp [pullEquiv, pullMap, twistEquiv, unitEquiv, rowUnit]
    have hlift : ∀ {g₁ g₂ : G} (_ : g₁ = g₂) (e₁ : B.ρ.act i g₁ = i)
        (e₂ : B.ρ.act i g₂ = i) (w : B.P i), (B.lift e₁).symm (B.lift e₂ w) = w := by
      rintro _ _ rfl _ _ _
      exact SemilinearEquiv.symm_apply_apply _ _
    exact hlift (one_mul 1) _ _ v))

/-- The actual `γ e`-semilinear bijection `P i ≃ P j` represented by correction `u`. -/
def eval {i j : I} {g : G} (e : B.ρ.act i g = j) (u : (B.CornerRing i)ˣ) :
    SemilinearEquiv (B.γ e).toRingEquiv (B.P i) (B.P j) :=
  (B.lift e).compLinearRight (asEquiv u)

theorem eval_apply {i j : I} {g : G} (e : B.ρ.act i g = j) (u : (B.CornerRing i)ˣ) (v : B.P i) :
    B.eval e u v = B.lift e (u.val.unop v) := rfl

theorem eval_unit (i : I) (v : B.P i) :
    B.eval (B.ρ.act_one i) (B.motion.unit i) v = v := by
  simp [eval_apply, motion, unitEquiv, rowUnit]

theorem eval_mul {i j k : I} {g h : G} (p : B.ρ.act i g = j) (q : B.ρ.act j h = k)
    (a : (B.CornerRing i)ˣ) (b : (B.CornerRing j)ˣ) (v : B.P i) :
    B.eval (chain p q) (B.motion.mul p q a b) v = B.eval q b (B.eval p a v) := by
  simp [eval_apply, Motion.mul, motion, pullEquiv, pullMap, twistEquiv, rowUnit]

theorem eval_conj {i j : I} {g : G} (e : B.ρ.act i g = j) (u : (B.CornerRing i)ˣ)
    (x : B.CornerRing j) (v : B.P i) :
    B.eval e u ((u.val * B.motion.pull e x * (u⁻¹).val).unop v) = x.unop (B.eval e u v) := by
  simp only [eval_apply, row_mul, motion, pullEquiv, pullMap, AlgEquiv.coe_mk,
    Equiv.coe_fn_mk, unop_op, LinearMap.coe_mk, AddHom.coe_mk]
  have hu : u.val.unop ((u⁻¹).val.unop ((B.lift e).symm (x.unop (B.lift e (u.val.unop v))))) =
      (B.lift e).symm (x.unop (B.lift e (u.val.unop v))) := by
    have hinv : u.val.unop.comp (u⁻¹).val.unop = LinearMap.id := congrArg unop (Units.inv_mul u)
    exact LinearMap.congr_fun hinv ((B.lift e).symm (x.unop (B.lift e (u.val.unop v))))
  rw [hu, (B.lift e).apply_symm_apply]

theorem eval_mul_left {i j : I} {g : G} (e : B.ρ.act i g = j)
    (a u : (B.CornerRing i)ˣ) (v : B.P i) :
    B.eval e (a * u) v = B.eval e u (a.val.unop v) := by
  simp [eval_apply]

/-- At the identity `g = 1`, `B.eval (ρ.act_one i) u` is a `K i`-linear automorphism of `P i`. -/
def evalOne (i : I) (u : (B.CornerRing i)ˣ) : B.P i ≃ₗ[B.K i] B.P i where
  toFun v := B.eval (B.ρ.act_one i) u v
  invFun v := (B.eval (B.ρ.act_one i) u).symm v
  left_inv := (B.eval (B.ρ.act_one i) u).symm_apply_apply
  right_inv := (B.eval (B.ρ.act_one i) u).apply_symm_apply
  map_add' := map_add _
  map_smul' r v := by
    change B.eval (B.ρ.act_one i) u (r • v) = r • B.eval (B.ρ.act_one i) u v
    rw [(B.eval (B.ρ.act_one i) u).map_smul]
    exact congrArg (· • _) (B.γ_one i r)

/-- A proper nonzero `K i`-submodule of `P i` is not preserved by all endomorphisms. -/
theorem exists_not_preserving {i : I} {L : Submodule (B.K i) (B.P i)}
    (hbot : L ≠ ⊥) (htop : L ≠ ⊤) :
    ∃ S : B.CornerRing i, ¬ ∀ v ∈ L, S.unop v ∈ L := by
  have hv : ∃ v ∈ L, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (eq_bot_iff.mpr fun v hv => h v hv)
  have hw : ∃ w : B.P i, w ∉ L := by
    by_contra h
    push Not at h
    exact htop (eq_top_iff.mpr fun w _ => h w)
  obtain ⟨v, hvL, hv0⟩ := hv
  obtain ⟨w, hwL⟩ := hw
  let S₀ : Submodule (B.K i) (B.P i) := Submodule.span (B.K i) {v}
  obtain ⟨W, hW⟩ := exists_isCompl S₀
  let proj : B.P i →ₗ[B.K i] S₀ := S₀.projectionOnto W hW
  let coord : S₀ →ₗ[B.K i] B.K i :=
    (LinearEquiv.toSpanNonzeroSingleton (B.K i) (B.P i) v hv0).symm.toLinearMap
  let f : End (B.K i) (B.P i) := (coord.comp proj).smulRight w
  refine ⟨op f, fun hpres => hwL ?_⟩
  have hproj : proj v = ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ :=
    Submodule.projectionOnto_apply_of_mem_left hW (Submodule.subset_span (Set.mem_singleton v))
  have hcoord : coord ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ = 1 := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton (B.K i) (B.P i) v hv0) 1 =
        ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ := Subtype.ext (one_smul _ v)
    change (LinearEquiv.toSpanNonzeroSingleton (B.K i) (B.P i) v hv0).symm
      ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ = 1
    rw [← h1]
    exact (LinearEquiv.toSpanNonzeroSingleton (B.K i) (B.P i) v hv0).symm_apply_apply 1
  have hfv : f v = w := by
    change coord (proj v) • w = w
    rw [hproj, hcoord, one_smul]
  simpa [hfv] using hpres v hvL

end CenterData

end CenterSpaces

end GI.Auxiliary.SingleExponential.Components.Synchronization
