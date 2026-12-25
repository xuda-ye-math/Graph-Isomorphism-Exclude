module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Aligned
public import GITheory.Auxiliary.SingleExponential.Operators.Chart

@[expose] public section

/-!
# Representatives over a center

A point stores an occurrence of an original center in the action on
the smaller stabilizer's cosets. Its index determines the fixed
representative. All center equalities are kept as explicit endpoints.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {r t z g h : G}

structure Place (M : Motion F ρ C) (b : I) {m : ℕ} (α : RightAction G (Fin m))
    (o : Fin m) (t : Fin m → G) : Prop where
  reach : ∀ i, α.act o (t i) = i
  fixes : α.stabilizer o ≤ fieldStab M b
  stable : ∀ a ∈ ρ.stabilizer b, ∀ g ∈ α.stabilizer o, a*g*a⁻¹ ∈ α.stabilizer o

structure Occurrence (ρ : RightAction G I) (b : I) {m : ℕ} (t : Fin m → G) (i : I) where
  idx : Fin m
  atCenter : ρ.act b (t idx) = i

namespace Place

variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    (L : Place M b α o t)

abbrev chart := Chart.centered o t L.reach
abbrev name (u : Fin m) (g : G) := L.chart.label u g

theorem relation (u : Fin m) (g : G) :
    t u * g = (L.name u g).val * t (α.act u g) :=
  (inv_mul_cancel_right _ _).symm

theorem name_fix (u : Fin m) (g : G) :
    (L.name u g).val ∈ fieldStab M b := L.fixes (L.name u g).property

include L in
theorem home (u : Fin m) (g : G) :
    ρ.act b (t (α.act u g)) = ρ.act (ρ.act b (t u)) g := by
  rw [← ρ.act_mul,L.relation,ρ.act_mul,(L.name_fix u g).1]

def next (p : Occurrence ρ b t i) (e : ρ.act i g = j) : Occurrence ρ b t j :=
  ⟨α.act p.idx g,by rw [L.home,p.atCenter,e]⟩

def shift (p q : Occurrence ρ b t i) : ρ.stabilizer b :=
  ⟨t q.idx * (t p.idx)⁻¹, by
    rw [ρ.mem_stabilizer,ρ.act_mul,q.atCenter]
    exact (ρ.act_eq_iff ..).mp p.atCenter⟩

theorem shift_eq (p q : Occurrence ρ b t i) :
    (shift p q).val * t p.idx = t q.idx := inv_mul_cancel_right _ _

theorem commute (p q : Occurrence ρ b t i) (e : ρ.act i g = j) :
    (shift p q).val * (L.name p.idx g).val =
      (L.name q.idx g).val * (shift (L.next p e) (L.next q e)).val := by
  apply mul_right_cancel (b := t (α.act p.idx g))
  rw [mul_assoc,← L.relation,← mul_assoc,shift_eq,mul_assoc]
  change _ = (L.name q.idx g).val *
    ((shift (L.next p e) (L.next q e)).val * t (L.next p e).idx)
  rw [shift_eq]
  exact L.relation _ _

def conjugate (a : ρ.stabilizer b) : α.stabilizer o →* α.stabilizer o :=
  (((MulAut.conj a.val).toMonoidHom.comp (α.stabilizer o).subtype).codRestrict
    (α.stabilizer o) fun g => L.stable _ a.property _ g.property)

theorem conjugate_val (a : ρ.stabilizer b) (g : α.stabilizer o) :
    (L.conjugate a g).val = a.val * g.val * a.val⁻¹ := rfl

variable [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]

theorem forward (p : Occurrence ρ b t i) (e : ρ.act i g = j) (u : (C i)ˣ) :
    ∃ s, Aligned M p.atCenter e (L.next p e).atCenter u s :=
  Aligned.fromSource _ e _ (L.relation _ _) (L.name_fix _ _) u

theorem backward (p : Occurrence ρ b t i) (e : ρ.act i g = j) (s : (C b)ˣ) :
    ∃ u, Aligned M p.atCenter e (L.next p e).atCenter u s :=
  Aligned.fromBase _ e _ (L.relation _ _) (L.name_fix _ _) s

end Place

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
