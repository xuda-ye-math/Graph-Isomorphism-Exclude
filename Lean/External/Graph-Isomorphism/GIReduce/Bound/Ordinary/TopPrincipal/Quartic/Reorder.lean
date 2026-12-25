module

public import GIReduce.Bound.Quartic.Inflation.Transport.Orbit
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Table

@[expose] public section

/-!
# Choosing the physical order of the fourth-power table

The concrete index set can use the length of a computed list. No
ordering of the original abstract family is required by the machine.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful GI.Tables

variable {p d b m ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
  {N : Frame.{0,0} p P d}

namespace Chart

variable (C : Chart N) (e : Fin m ≃ Fin C.count)

def reorderedAction : RightAction N.G (Fin m) where
  act i g := e.symm (C.labels.act (e i) g)
  act_one i := by rw [C.labels.act_one,e.symm_apply_apply]
  act_mul i g h := by rw [e.apply_symm_apply,C.labels.act_mul]

theorem reordered_act (i : Fin m) (g : N.G) :
    e ((C.reorderedAction e).act i g) = C.labels.act (e i) g :=
  e.apply_symm_apply _

include e in
theorem reordered_count : m = C.count := by
  simpa only [Fintype.card_fin] using Fintype.card_congr e

def reordered : Chart N where
  count := m
  small := (C.reordered_count e).trans_le C.small
  labels := C.reorderedAction e
  W i := C.W (e i)
  read i := C.read (e i)
  transport i g v u h := by rw [C.reordered_act]; exact C.transport _ _ _ _ h
  separate v u h := C.separate v u (fun i => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j)

theorem reordered_entries (x : N.VectorPair) (i j : Fin m) :
    (C.reordered e).entries x i j = C.entries x (e i) (e j) := by
  ext g
  change (e.symm (C.labels.act (e i) g) = j ∧ _) ↔ (_ ∧ _)
  rw [Equiv.symm_apply_eq]
  rfl

theorem reordered_matches (x : N.VectorPair) :
    Matches (C.reordered e).labels ((C.reordered e).entries x) =
      Matches C.labels (C.entries x) := by
  ext g
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    have hj := h j
    erw [C.reordered_entries e,show e ((C.reordered e).labels.act j g) =
      C.labels.act (e j) g from C.reordered_act e j g] at hj
    exact hj
  · intro h j
    erw [C.reordered_entries e,show e ((C.reordered e).labels.act j g) =
      C.labels.act (e j) g from C.reordered_act e j g]
    exact h _

theorem reordered_stab (i : Fin m) :
    (C.reordered e).labels.stabilizer i = C.labels.stabilizer (e i) := by
  ext g
  exact Equiv.symm_apply_eq e

def transportAnswer (H K : Subgroup N.G) (eq : H = K)
    (s : ℕ) (test : N.G → Prop) (a : Answer H) (ha : answers a = {g | test g.val})
    (h : Compact s a) : {z : Answer K // answers z = {g | test g.val} ∧ Compact s z} := by
  subst K
  exact ⟨a,ha,h⟩

def reorderedLocal (x : N.VectorPair) (i : Fin m) (L : C.Local x (e i) b) :
    (C.reordered e).Local x i b :=
  let r := transportAnswer (N := N) _ _ (C.reordered_stab e i).symm (Fintype.card P)
    (fun g => C.read (e i) (N.action.act g x.source) = C.read (e i) x.target)
    L.reply L.exact L.short
  ⟨r.val,r.property.1,r.property.2,L.work,L.bound⟩

private theorem transportAnswer_shift (H K : Subgroup N.G) (eq : H = K)
    (s : ℕ) (test : N.G → Prop) (a : Answer H) (ha : answers a = {g | test g.val})
    (h : Compact s a) (g : N.G) :
    Dispatch.Result.shift K.subtype g ((transportAnswer (N := N) H K eq s test a ha h).val) =
      Dispatch.Result.shift H.subtype g a := by
  subst K
  rfl

/-- After leaving the stabilizer, the ordered list of generators and
the representative are unchanged, even when the reply is shifted. -/
theorem reorderedLocal_shift (x : N.VectorPair) (i : Fin m) (L : C.Local x (e i) b) (g : N.G) :
    Dispatch.Result.shift ((C.reordered e).labels.stabilizer i).subtype g
      (C.reorderedLocal e x i L).reply =
    Dispatch.Result.shift (C.labels.stabilizer (e i)).subtype g L.reply :=
  transportAnswer_shift (N := N) _ _ (C.reordered_stab e i).symm (Fintype.card P)
    (fun a => C.read (e i) (N.action.act a x.source) = C.read (e i) x.target)
    L.reply L.exact L.short g

theorem reordered_test (i j : Fin m) (g : N.G) :
    (C.reordered e).labels.act i g = j ↔ C.labels.act (e i) g = e j :=
  Equiv.symm_apply_eq e

theorem reordered_tests (i : Fin m) :
    Sift.SameOrbitTests (C.reordered e).labels C.labels i (e i) N.gens := by
  intro g _ h _
  change e.symm _ = e.symm _ ↔ _
  exact e.symm.injective.eq_iff

theorem reordered_mover (i j : Fin m) :
    (C.reordered e).mover i j = C.mover (e i) (e j) := by
  unfold mover
  rw [(C.reordered_tests e i).orbitReps_eq]
  apply List.find?_congr
  intro g _
  exact decide_eq_decide.mpr (C.reordered_test e i j g)

private theorem solve_data (x : N.VectorPair) (i j : Fin C.count)
    (A : ∀ y k, C.Local y k b) :
    (C.solve x i j A).reply.data =
      match C.mover i j with
      | none => none
      | some g => Dispatch.Result.shift (C.labels.stabilizer i).subtype g
        (A (back x g) i).reply := by
  unfold solve
  split <;> rename_i he <;> (conv_rhs => rw [he]) <;> rfl

theorem reordered_cell (x : N.VectorPair) (i j : Fin m)
    (A : ∀ y k, C.Local y k b) :
    ((C.reordered e).solve x i j
      (fun y k => C.reorderedLocal e y k (A y (e k)))).reply.data =
        (C.solve x (e i) (e j) A).reply.data := by
  erw [solve_data,solve_data]
  erw [C.reordered_mover e i j]
  cases C.mover (e i) (e j) with
  | none => rfl
  | some g => exact C.reorderedLocal_shift e (back x g) i _ g

end Chart

namespace LocalTable

variable (T : LocalTable N ℓ k) (e : Fin m ≃ Fin T.plan.chart.count)

def reordered : LocalTable N ℓ k where
  plan := ⟨T.plan.chart.reordered e,T.plan.setup,T.plan.limit,
    fun x i => T.plan.chart.reorderedLocal e x i (T.plan.localSolve x (e i))⟩
  setup := T.setup
  rows := (T.plan.chart.reordered_count e).trans_le T.rows
  exact x := (T.plan.chart.reordered_matches e x).trans (T.exact x)

theorem reordered_matrix (x : N.VectorPair) (i j : Fin m) :
    (T.reordered e).engine.matrix x i j = T.engine.matrix x (e i) (e j) :=
  T.plan.chart.reordered_cell e x i j T.plan.localSolve

end LocalTable

end GI.Vector.Affine.Frame.Coordinate
