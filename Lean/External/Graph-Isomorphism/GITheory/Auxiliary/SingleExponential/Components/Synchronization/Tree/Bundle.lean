module

public import GITheory.Auxiliary.SingleExponential.Operators.Leaves
public import Mathlib.Algebra.Group.MinimalAxioms

@[expose] public section

/-!
# Simultaneous sections of all source rows

A row correction is tied to its starting corner. The product reads its
second correction at the moved row and includes the defect of the two
chosen lifts. Keeping the label together with all its row corrections
gives a group over the permutation group. Thus a finite list of lifted
generators suffices to recover a section at an arbitrary label.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Leaves

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}

structure Bundle (D : Leaves M σ c) where
  g : G
  row : ∀ z, (C (c z))ˣ
  pass : ∀ z, row z ∈ D.S z g

namespace Bundle

variable {D : Leaves M σ c}

@[ext] theorem ext {a b : Bundle D} (hg : a.g = b.g) (hr : ∀ z, a.row z = b.row z) :
    a = b := by
  cases a
  cases b
  congr
  exact funext hr

instance : One (Bundle D) := ⟨⟨1, fun z => M.unit (c z), D.one⟩⟩

instance : Mul (Bundle D) where
  mul a b := ⟨a.g * b.g,
    fun z => M.mul (D.step z a.g) (D.step (σ.act z a.g) b.g) (a.row z) (b.row (σ.act z a.g)),
    fun z => D.mul (a.pass z) (b.pass _)⟩

theorem assoc (a b t : Bundle D) : a * b * t = a * (b * t) := by
  refine ext (mul_assoc a.g b.g t.g) fun z => ?_
  have step (w : Z) (hw : w = σ.act (σ.act z a.g) b.g)
      (e : ρ.act (c z) (a.g * b.g) = c w) :
      M.mul e (D.step w t.g) ((a * b).row z) (t.row w) = (a * (b * t)).row z := by
    subst w
    refine (M.assoc (D.step z a.g) (D.step (σ.act z a.g) b.g)
      (D.step (σ.act (σ.act z a.g) b.g) t.g) (a.row z)
      (b.row (σ.act z a.g)) (t.row (σ.act (σ.act z a.g) b.g))).trans ?_
    exact M.mul_end _ _ (D.step (σ.act z a.g) (b.g * t.g)) _ _
  exact step _ (σ.act_mul z a.g b.g) (D.step z _)

theorem right_one (a : Bundle D) : a * 1 = a := by
  refine ext (mul_one a.g) fun z => ?_
  exact (M.mul_end (D.step z a.g) (D.step (σ.act z a.g) 1)
    (ρ.act_one _) (a.row z) (M.unit _)).trans (M.mul_unit _ _)

variable [∀ i, Finite (C i)]

theorem hasInverse (a : Bundle D) : ∃ b : Bundle D, a * b = 1 := by
  choose v hv he using fun z => D.inverse (a.pass z)
  have section_exists (w : Z) : ∃ b ∈ D.S w a.g⁻¹, ∀ z, ∀ e : σ.act z a.g = w,
      M.mul ((D.step z a.g).trans (congrArg c e)) (D.step w a.g⁻¹) (a.row z) b =
        M.unit (c z) := by
    obtain ⟨x, rfl⟩ := (σ.actEquiv a.g).surjective w
    refine ⟨v x, hv x, fun z e => ?_⟩
    have ez : z = x := (σ.actEquiv a.g).injective e
    subst z
    exact he x
  choose b hb eq using section_exists
  exact ⟨⟨a.g⁻¹, b, hb⟩, ext (mul_inv_cancel a.g) fun z => eq _ z rfl⟩

instance : Inv (Bundle D) := ⟨fun a => (hasInverse a).choose⟩

instance : Group (Bundle D) :=
  Group.ofRightAxioms assoc right_one (fun a => (hasInverse a).choose_spec)

def down (D : Leaves M σ c) : Bundle D →* G where
  toFun := g
  map_one' := rfl
  map_mul' _ _ := rfl

def chosen (D : Leaves M σ c) (g : G) : Bundle D :=
  ⟨g, fun z => D.U z g, fun z => D.base z g⟩

theorem inverse_label (a : Bundle D) : (a⁻¹).g = a.g⁻¹ := map_inv (down D) a

/-- Recover the inverse by a pullback in the inverse direction. -/
theorem inverse_row (a : Bundle D) (z : Z) :
    (a⁻¹).row z = M.unit (c z) *
      (M.twist (D.step z (a⁻¹).g) (D.step (σ.act z (a⁻¹).g) a.g))⁻¹ *
      (M.send (D.step z (a⁻¹).g) (a.row (σ.act z (a⁻¹).g)))⁻¹ := by
  have undo {H : Type} [Group H] (u v t e : H) (h : u * v * t = e) :
      u = e * t⁻¹ * v⁻¹ := by
    subst e
    simp [mul_assoc]
  exact undo _ _ _ _ (congrArg (fun x : Bundle D => x.row z) (inv_mul_cancel a))

end Bundle
end GI.Auxiliary.SingleExponential.Operators.Leaves
