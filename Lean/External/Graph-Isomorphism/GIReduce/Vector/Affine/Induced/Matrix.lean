module

public import GIReduce.Vector.Affine.Induced.Route

@[expose] public section

/-!
# Local projective transport on all pairs of induced rows

The same child presentation is used on every pair. Its permutation
kernel is scalar and consequently fixes every annihilator. Thus no
local constraints are lost by projecting the returned cosets.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Chain

open GI.FiniteAlgebra.Transport Equiv

variable {a R : ℕ} [DecidableEq P] (C : N.Chain a R)

abbrev Local := Perm (Fin C.packed.size)

def branchCost :=
  C.packed.packet.cover.index * (LetterCover.cap C.packed.packet.cover.count + 1)

def entry (x y : C.last.child.V) :
    Dispatch.Result (C.packed.map '' C.last.child.projectiveSet x y) 0 C.branchCost := by
  let z := C.packed.packet.cover.merged x y
  refine ⟨z.answer.map (GeneratorCoset.project C.packed.map),?_,z.work,z.bound⟩
  refine Eq.trans ?_ (congrArg (fun S => C.packed.map '' S) z.correct)
  cases z.answer with
  | none => exact (Set.image_empty _).symm
  | some b => exact GeneratorCoset.project_correct _ _

theorem saturated (x y : C.last.child.V) (g : C.last.child.G) :
    C.packed.map g ∈ C.packed.map '' C.last.child.projectiveSet x y ↔
      g ∈ C.last.child.projectiveSet x y := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨u,hu,e⟩
  have hk := C.kernel (show u⁻¹*g ∈ C.packed.map.ker by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel])
  let ρ := C.last.child.action.adjoint
  have he : ρ.act (u⁻¹*g) = LinearMap.id :=
    LinearMap.ext ((ρ.left_eq_one _).mp hk)
  change ρ.subspaces.act _ g = _
  rw [← mul_inv_cancel_left u g,RightAction.act_mul,LinearRight.subspaces_act,he,Submodule.map_id]
  exact hu

variable (v w : N.V)

def cell (i j : C.last.Row) := C.entry (C.last.row v i) (C.last.row w j)

def matrix := Vector.ofFn fun i : C.last.Row => Vector.ofFn fun j : C.last.Row =>
  let z := C.cell v w i j
  (z.answer,z.work)

abbrev grid : Tables.Grid C.Local :=
  let b := C.matrix v w
  ⟨C.last.reps.length,fun i j => ((b.get i).get j).1⟩

theorem grid_exact (i j : C.last.Row) :
    Tables.entries (C.grid v w).cell i j =
      C.packed.map '' C.last.child.projectiveSet (C.last.row v i) (C.last.row w j) := by
  change answers ((C.matrix v w)[i.val][j.val]).1 = _
  rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]
  exact (C.cell v w i j).correct

theorem rectangle : Rectangle (Tables.entries (C.grid v w).cell) := by
  intro j j' k k' g h r hg hh hr
  rw [C.grid_exact] at hg hh hr ⊢
  obtain ⟨u,hu,rfl⟩ := hg
  obtain ⟨b,hb,rfl⟩ := hh
  obtain ⟨t,ht,rfl⟩ := hr
  exact ⟨u*b⁻¹*t,C.last.child.action.adjoint.subspaces.act_ternary hu hb ht,
    by rw [map_mul,map_mul,map_inv]⟩

def total := ∑ i : C.last.Row, ∑ j : C.last.Row, ((C.matrix v w).get i |>.get j).2

theorem total_bound : C.total v w ≤ N.dimension ^ 2 * C.branchCost := by
  have h (i j : C.last.Row) : ((C.matrix v w).get i |>.get j).2 ≤ C.branchCost := by
    change ((C.matrix v w)[i.val][j.val]).2 ≤ _
    rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]
    simpa using (C.cell v w i j).bound
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left C.last.bound 2))
  simpa [total,Restriction.Row,sq,mul_assoc] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j)

end Chain
end GI.Vector.Affine.Frame
