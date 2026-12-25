module

public import GIReduce.Vector.Affine.Entries.Service

@[expose] public section

/-!
# Expressing every table row in a single local module

Choose a base label and one element carrying it to each row. Moving
the affine source and target back to the base quotient reduces every
entry to transport by a loop based at that label.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

variable (w i)

def route (j : w.Index) (g : N.G) : w.labels.stabilizer i :=
  ⟨w.send i j * g * (w.send i (w.labels.act j g))⁻¹,by
    rw [w.labels.mem_stabilizer,w.labels.act_mul,w.labels.act_mul,w.send_spec]
    exact (w.labels.act_eq_iff _ _ _).mp (w.send_spec _ _)⟩

theorem route_one (j : w.Index) : w.route i j 1 = 1 := by
  apply Subtype.ext
  simp [route]

theorem route_mul (j : w.Index) (g h : N.G) :
    w.route i j (g*h) = w.route i j g * w.route i (w.labels.act j g) h := by
  apply Subtype.ext
  simp [route,mul_assoc,w.labels.act_mul]

abbrev affine : RightAction N.G N.V := N.action.affine x.f x.cocycle

def back (j : w.Index) (v : N.V) : w.system.Component i :=
  (w.system.window i).mkQ ((affine (x := x)).act v (w.send i j)⁻¹)

theorem back_eq (j : w.Index) (v u : N.V) :
    w.back i j v = w.back i j u ↔ v-u ∈ w.system.window j := by
  rw [back,back,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  change N.action.act (w.send i j)⁻¹ v + _ - (N.action.act (w.send i j)⁻¹ u + _) ∈ _ ↔ _
  rw [add_sub_add_right_eq_sub,← map_sub]
  constructor
  · intro h
    have he := w.system.moves_window i (w.send i j) h
    rw [← N.action.act_mul,inv_mul_cancel,N.action.act_one] at he
    exact (w.send_spec i j) ▸ he
  · intro h
    have he := w.system.moves_window j (w.send i j)⁻¹ h
    have he' : w.system.labels.act j (w.send i j)⁻¹ = i :=
      (w.labels.act_eq_iff _ _ _).mp (w.send_spec _ _)
    rwa [he'] at he

theorem back_act (j : w.Index) (v : N.V) (g : N.G) :
    (w.localAction i).act (w.back i j v) (w.route i j g) =
      w.back i (w.labels.act j g) ((affine (x := x)).act v g) := by
  have he : (w.send i j)⁻¹ * (w.route i j g).val = g * (w.send i (w.labels.act j g))⁻¹ := by
    simp [route,mul_assoc]
  let a := (affine (x := x)).act v (w.send i j)⁻¹
  change (w.system.localLinear i).act (w.route i j g) ((w.system.window i).mkQ a) +
    (w.system.window i).mkQ (x.f _) = _
  rw [w.system.local_apply i (w.route i j g) a,← map_add]
  change (w.system.window i).mkQ ((affine (x := x)).act a (w.route i j g).val) = _
  unfold back a
  rw [← RightAction.act_mul,he,RightAction.act_mul]

def source (j : w.Index) := w.back i j 0
def target (j : w.Index) := w.back i j x.target

theorem test_iff (j : w.Index) (g : N.G) :
    (w.localAction i).act (w.source i j) (w.route i j g) =
      w.target i (w.labels.act j g) ↔ g ∈ w.system.table x.target j (w.labels.act j g) := by
  rw [source,target,w.back_act,w.back_eq]
  change N.action.act g 0 + x.f g - x.target ∈ _ ↔ _ ∧ _
  rw [map_zero,zero_add]
  exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

end GI.Vector.Affine.Job.Seed
