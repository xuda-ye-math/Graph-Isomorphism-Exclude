module

public import GIReduce.Bound.Ordinary.Elementary.Slots

@[expose] public section

/-!
# A permutation source for a module

A subgroup of the ambient permutation group maps additively onto
the module. Every linear action is induced by conjugation on this
subgroup. The conjugators need not be uniquely specified. All
compatible pairs form a group projecting onto the acting group,
and containing the source subgroup in its kernel.
-/

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] (H : Type) [Group H]
    {D V : Type} [Group D] [AddCommGroup V] [Module (ZMod p) V]

def Realizes (ρ : LinearRight (ZMod p) D V) (A : Subgroup H) (f : A → V)
    (g : H) (d : D) : Prop :=
  ∀ x : A, ∃ y : A, y.val = g⁻¹ * x.val * g ∧ f y = ρ.act d (f x)

structure Origin (ρ : LinearRight (ZMod p) D V) where
  A : Subgroup H
  project : A → V
  mul : ∀ x y, project (x*y) = project x + project y
  onto : Function.Surjective project
  lift : ∀ d : D, ∃ g : H, Realizes H ρ A project g d ∧ Realizes H ρ A project g⁻¹ d⁻¹

variable {H} {ρ : LinearRight (ZMod p) D V}

namespace Realizes

variable {A : Subgroup H} {f : A → V} {g h : H} {d e : D}

theorem one : Realizes H ρ A f 1 1 :=
  fun x => ⟨x,by simp,by rw [ρ.act_one]⟩

theorem mul (hd : Realizes H ρ A f g d) (he : Realizes H ρ A f h e) :
    Realizes H ρ A f (g*h) (d*e) := by
  intro x
  obtain ⟨y,hy,hm⟩ := hd x
  obtain ⟨z,hz,hn⟩ := he y
  exact ⟨z,by rw [hz,hy,mul_inv_rev]; simp only [mul_assoc],by rw [hn,hm,ρ.act_mul]⟩

end Realizes

namespace Origin

variable (S : Origin H ρ)

def carrier : Subgroup (H × D) where
  carrier := {x | Realizes H ρ S.A S.project x.1 x.2 ∧ Realizes H ρ S.A S.project x.1⁻¹ x.2⁻¹}
  one_mem' := ⟨Realizes.one,by simp only [Prod.fst_one,Prod.snd_one,inv_one]; exact Realizes.one⟩
  mul_mem' hx hy := ⟨hx.1.mul hy.1,by
    simp only [Prod.fst_mul,Prod.snd_mul,mul_inv_rev]
    exact hy.2.mul hx.2⟩
  inv_mem' hx := ⟨hx.2,by simp only [Prod.fst_inv,Prod.snd_inv,inv_inv]; exact hx.1⟩

def source : S.carrier →* H := (MonoidHom.fst _ _).comp S.carrier.subtype

def target : S.carrier →* D := (MonoidHom.snd _ _).comp S.carrier.subtype

theorem surjective : Function.Surjective S.target := by
  intro d
  obtain ⟨g,hg⟩ := S.lift d
  exact ⟨⟨(g,d),hg⟩,rfl⟩

theorem conjugates (g : S.carrier) :
    Realizes H ρ S.A S.project (S.source g) (S.target g) := g.property.1

theorem identity : S.project 1 = 0 :=
  add_right_cancel ((S.mul 1 1).symm.trans (by rw [one_mul,zero_add]))

theorem inverse (x : S.A) : S.project x⁻¹ = - S.project x :=
  eq_neg_of_add_eq_zero_left ((S.mul _ _).symm.trans (by rw [inv_mul_cancel,S.identity]))

theorem trivial (g : S.A) : Realizes H ρ S.A S.project g.val 1 := by
  intro x
  refine ⟨g⁻¹*x*g,rfl,?_⟩
  rw [S.mul,S.mul,S.inverse,ρ.act_one]
  abel

def inner : S.A →* S.carrier :=
  (S.A.subtype.prod (1 : S.A →* D)).codRestrict _ fun x =>
    ⟨S.trivial x,by change Realizes _ _ _ _ _ (1 : D)⁻¹; rw [inv_one]; exact S.trivial x⁻¹⟩

theorem inner_source (x : S.A) : S.source (S.inner x) = x.val := rfl

theorem inner_target (x : S.A) : S.target (S.inner x) = 1 := rfl

variable {E W : Type} [Group E] [AddCommGroup W] [Module (ZMod p) W]
    (σ : LinearRight (ZMod p) E W) (φ : E →* D) (q : V →ₗ[ZMod p] W)
    (hq : Function.Surjective q) (he : ∀ g v, q (ρ.act (φ g) v) = σ.act g (q v))

def pull : Origin H σ where
  A := S.A
  project x := q (S.project x)
  mul x y := by rw [S.mul,map_add]
  onto := hq.comp S.onto
  lift := by
    intro d
    obtain ⟨g,hg,hi⟩ := S.lift (φ d)
    refine ⟨g,?_,?_⟩
    · intro x
      obtain ⟨y,hy,h⟩ := hg x
      exact ⟨y,hy,by simp only [h,he]⟩
    · intro x
      obtain ⟨y,hy,h⟩ := hi x
      exact ⟨y,hy,by simp only [h,← map_inv,he]⟩

end Origin
end GI.Vector.Source
