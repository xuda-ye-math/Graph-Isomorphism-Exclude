module

public import GIReduce.Vector.Affine.Factors.Orbit

@[expose] public section

/-!
# A finite computational domain for the factor labels

The equality test is only needed on the orbit, so no equality
test on the entire subgroup lattice is used.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

def Index := OrbitTest.Point w.shifts w.T

def labels : RightAction N.G w.Index := OrbitTest.action w.shifts w.T

def label (g : N.G) : w.Index := (⟦g⟧ : OrbitTest.Point w.shifts w.T)

theorem label_surjective : Function.Surjective w.label :=
  fun i => Quotient.inductionOn i (fun g => ⟨g,rfl⟩)

theorem label_act (g h : N.G) : w.labels.act (w.label g) h = w.label (g*h) := rfl

def factor : w.Index → Subgroup w.S := OrbitTest.value w.shifts w.T

theorem factor_label (g : N.G) : w.factor (w.label g) = w.moved g := rfl

theorem injective : Function.Injective w.factor :=
  OrbitTest.value_injective w.shifts w.T

theorem factor_act (i : w.Index) (g : N.G) :
    w.factor (w.labels.act i g) = (w.factor i).map (w.shift g).toMonoidHom := by
  obtain ⟨a,rfl⟩ := w.label_surjective i
  exact w.shifts.act_mul w.T a g

instance normal_factor (i : w.Index) : (w.factor i).Normal := by
  obtain ⟨a,rfl⟩ := w.label_surjective i
  rw [w.factor_label]
  infer_instance

theorem factor_minimal (i : w.Index) : MinimalNormal (w.factor i) := by
  obtain ⟨a,rfl⟩ := w.label_surjective i
  exact w.moved_minimal a

noncomputable def factorEquiv (i : w.Index) : w.T ≃* w.factor i :=
  let g := (w.label_surjective i).choose
  let e := (w.shift g).subgroupMap w.T
  e.trans (MulEquiv.subgroupCongr (show w.moved g = w.factor i from
    congrArg w.factor (w.label_surjective i).choose_spec))

instance simple_factor (i : w.Index) : IsSimpleGroup (w.factor i) :=
  (w.factorEquiv i).symm.isSimpleGroup

instance perfect_factor (i : w.Index) : Group.IsPerfect (w.factor i) :=
  Group.IsPerfect.ofSurjective (f := (w.factorEquiv i).toMonoidHom) (w.factorEquiv i).surjective

variable [DecidableEq P]

instance eq : DecidableEq w.Index := OrbitTest.equality w.shifts w.T w.test

def points := w.reps.map w.label

theorem complete (i : w.Index) : i ∈ w.points := by
  obtain ⟨g,rfl⟩ := w.label_surjective i
  obtain ⟨r,hr,he⟩ := w.covers.2 g
  exact List.mem_map.mpr ⟨r,hr,w.injective he⟩

theorem nodup : w.points.Nodup :=
  List.Nodup.of_map w.factor (by rw [points,List.map_map]; exact w.distinct)

instance finiteIndex : Fintype w.Index := Fintype.ofList w.points w.complete

theorem degree : Fintype.card w.Index ≤ Fintype.card P ^ 2 := by
  rw [← Finset.card_univ,← show w.points.toFinset = Finset.univ from
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (w.complete i)),
    List.toFinset_card_of_nodup w.nodup,points,List.length_map]
  exact w.covers.1

def pos (i : w.Index) : N.G :=
  ((w.reps.find? fun g => decide (w.label g = i))).getD 1

theorem pos_spec (i : w.Index) : w.label (w.pos i) = i := by
  unfold pos
  cases h : w.reps.find? (fun g => decide (w.label g = i)) with
  | none =>
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (w.complete i)
    exact False.elim (List.find?_eq_none.mp h r hr (decide_eq_true he))
  | some g =>
    have he := List.find?_some h
    exact of_decide_eq_true he

def send (i j : w.Index) : N.G := (w.pos i)⁻¹ * w.pos j

theorem send_spec (i j : w.Index) : w.labels.act i (w.send i j) = j := by
  conv => lhs; arg 2; rw [← w.pos_spec i]
  rw [send,w.label_act,← mul_assoc,mul_inv_cancel,one_mul,w.pos_spec]

end GI.Vector.Affine.Job.Seed
