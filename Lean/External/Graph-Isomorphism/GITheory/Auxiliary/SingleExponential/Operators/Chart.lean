module

public import GIModel.Action

@[expose] public section

/-!
# Local labels on a transitive set

Representatives taking the base point to each index express all
comparisons in one stabilizer. The intermediate representatives
cancel under composition.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

variable {G H I : Type*} [Group G] [Group H] {ρ : RightAction G I}

structure Chart (ρ : RightAction G I) (H : Type*) [Group H] where
  label : I → G → H
  one : ∀ i, label i 1 = 1
  mul : ∀ i g h, label i (g*h) = label i g * label (ρ.act i g) h
  onto : ∀ i j a, ∃ g, ρ.act i g = j ∧ label i g = a

namespace Chart

variable (A : Chart ρ H)

theorem inv (i : I) (g : G) : A.label (ρ.act i g) g⁻¹ = (A.label i g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← A.mul,mul_inv_cancel,A.one])

def singleAction (G : Type*) [Group G] : RightAction G Unit :=
  ⟨fun i _ => i,fun _ => rfl,fun _ _ _ => rfl⟩

def single (G : Type*) [Group G] : Chart (singleAction G) G where
  label _ g := g
  one _ := rfl
  mul _ _ _ := rfl
  onto _ _ a := ⟨a,Subsingleton.elim _ _,rfl⟩

variable (o : I) (t : I → G) (ht : ∀ i, ρ.act o (t i) = i)

def transfer (i j : I) (a : ρ.stabilizer o) := (t i)⁻¹ * a.val * t j

include ht in
theorem moves (i j : I) (a : ρ.stabilizer o) : ρ.act i (transfer o t i j a) = j := by
  have e : ρ.act i (t i)⁻¹ = o := (ρ.act_eq_iff ..).mp (ht i)
  rw [transfer,ρ.act_mul,ρ.act_mul,e,(ρ.mem_stabilizer _ _).mp a.property,ht]

def centered : Chart ρ (ρ.stabilizer o) where
  label i g := ⟨t i * g * (t (ρ.act i g))⁻¹,by
    rw [ρ.mem_stabilizer,ρ.act_mul,ρ.act_mul,ht]
    exact (ρ.act_eq_iff ..).mp (ht _)⟩
  one i := Subtype.ext (by simp)
  mul i g h := Subtype.ext (by
    simp only [Subgroup.coe_mul,ρ.act_mul,mul_assoc,inv_mul_cancel_left])
  onto i j a := ⟨transfer o t i j a,moves o t ht i j a,Subtype.ext (by
    simp only [moves o t ht]
    rw [transfer]
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one])⟩

include ht in
theorem transfer_iff (i j : I) (g : G) (a : ρ.stabilizer o) :
    ρ.act i g = j ∧ (centered o t ht).label i g = a ↔ g = transfer o t i j a := by
  constructor
  · rintro ⟨rfl,rfl⟩
    simp only [centered,transfer,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  rintro rfl
  refine ⟨moves o t ht _ _ _,Subtype.ext ?_⟩
  simp only [centered,moves o t ht]
  simp only [transfer,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

end Chart
end GI.Auxiliary.SingleExponential.Operators
