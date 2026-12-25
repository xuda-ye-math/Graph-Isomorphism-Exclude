module

public import GIReduce.Vector.Affine.Induced.Matrix
public import GIReduce.Vector.Affine.Assembly.Pull

@[expose] public section

/-!
# Assembly of the induced projective transporter

The first independent coset compares the projected annihilators. The
correlated image forces all local comparisons to use the same original
cover element. The solution is lifted with all generators of the kernel.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Chain

open GI.FiniteAlgebra.Transport Equiv

variable {a R : ℕ} [DecidableEq P] (C : N.Chain a R)

abbrev Ambient := Wreath C.Local C.last.Row

def induce : N.G →* C.Ambient where
  toFun g := ⟨fun j => C.packed.map (C.last.route j g),C.last.outer.toPerm g⟩
  map_one' := Wreath.ext (funext fun j => by simp [Restriction.route_one]) (map_one _)
  map_mul' g h := by
    refine Wreath.ext (funext fun j => ?_) (map_mul _ _ _)
    change C.packed.map (C.last.route j (g*h)) =
      C.packed.map (C.last.route j g) *
        C.packed.map (C.last.route ((C.last.outer.toPerm g)⁻¹ j) h)
    rw [C.last.outer.inv_toPerm_apply,C.last.route_mul,map_mul]

def width := C.last.reps.length + C.last.reps.length * C.packed.size

theorem width_bound : C.width ≤ N.dimension + N.dimension * domainBound d a N.dimension :=
  Nat.add_le_add C.last.bound (Nat.mul_le_mul C.last.bound C.size)

def encode : C.Ambient →* Perm (Fin C.width) :=
  Wreath.numbered C.last.reps.length (MonoidHom.id _)

theorem injective : Function.Injective C.encode :=
  Wreath.numbered_injective _ _ Function.injective_id

def action : N.G →* Perm (Fin C.width) := C.encode.comp C.induce

variable (v w : N.V)

def projective : Set N.G := {g | ∀ i,
  C.last.child.action.annihilator (C.last.row (N.action.act g v) i) =
    C.last.child.action.annihilator (C.last.row w i)}

theorem projective_iff (g : N.G) :
    (∀ j, (C.induce g).base j ∈ Tables.entries (C.grid v w).cell j
      ((C.induce g).outer⁻¹ j)) ↔ g ∈ C.projective v w := by
  change (∀ j, C.packed.map (C.last.route j g) ∈ Tables.entries (C.grid v w).cell j
    ((C.last.outer.toPerm g)⁻¹ j)) ↔ _
  simp only [C.last.outer.inv_toPerm_apply,C.grid_exact,C.saturated,
    C.last.child.projective_mem,← C.last.row_act]
  exact ((C.last.outer.actEquiv g).surjective.forall (p := fun i =>
    C.last.child.action.annihilator (C.last.row (N.action.act g v) i) =
      C.last.child.action.annihilator (C.last.row w i))).symm

def represent (z : (C.grid v w).Assignment) := z.coset.project C.encode

theorem represent_iff (z : (C.grid v w).Assignment) (g : N.G) :
    C.action g ∈ (C.represent v w z).solutions ↔ g ∈ C.projective v w := by
  rw [represent,GeneratorCoset.project_correct,action,MonoidHom.comp_apply,C.injective.mem_set_image]
  exact (z.coset_iff (C.rectangle v w) _).trans (C.projective_iff v w g)

def allowed : Option (GeneratorCoset (Perm (Fin C.width))) :=
  match h : (C.grid v w).find with
  | none => none
  | some _ => some (C.represent v w ((C.grid v w).success h))

theorem allowed_exact : C.action ⁻¹' answers (C.allowed v w) = C.projective v w := by
  ext g
  rw [Set.mem_preimage,allowed]
  split
  next h =>
    refine iff_of_false id fun hg => ?_
    have he := (C.projective_iff v w g).mpr hg
    exact (C.grid v w).failure (C.rectangle v w) h (C.induce g).outer⁻¹ (fun j => ⟨_,he j⟩)
  next h => exact C.represent_iff v w _ g

def transport (E : Short.Engine) := N.solve C.action E (C.allowed v w)

theorem transport_exact (E : Short.Engine) :
    answers (C.transport v w E).1 = C.projective v w :=
  (N.solve_exact C.action E _).trans (C.allowed_exact v w)

end Chain
end GI.Vector.Affine.Frame
