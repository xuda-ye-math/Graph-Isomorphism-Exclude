module

public import GIReduce.LogSquared.Tables.Tag

@[expose] public section

/-!
# What a stored entry checks on the original rows

A fiber only needs to cover the rows of its parent. It need not be a
partition. An incidence layer can therefore repeat a child under several
distinct tags without introducing a new constraint.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (hg : GammaHat d L) (rels : List G) (hr : listGroup rels = μ.ker)

variable {X : Type} (test : X → G → Prop) (D : Fin n → Set X) (E : Fin m → Set X)
    (p : Layer ρ σ)

def Checks (ρ : RightAction G (Fin n)) (T : Table G (Fin n)) : Prop :=
  ∀ i g, g ∈ T i (ρ.act i g) ↔ ∀ x ∈ D i, test x g

def FiberCover : Prop :=
  ∀ a x, x ∈ E a ↔ ∃ i, p.parent i = a ∧ x ∈ D i

theorem Checks.parent {T : Table G (Fin n)} (ht : Checks test D ρ T)
    (hp : FiberCover D E p) : Checks test E σ (p.table T) := by
  intro a g
  rw [p.table_iff]
  constructor
  · intro h x hx
    obtain ⟨i,hi,hx⟩ := (hp a x).mp hx
    exact (ht i g).mp (h.2 i hi) x hx
  intro h
  exact ⟨rfl,fun i hi => (ht i g).mpr fun x hx => h x ((hp a x).mpr ⟨i,hi,hx⟩)⟩

theorem Checks.copy (c : Cells G m) (ht : Checks test E σ (entries c)) :
    Checks test (E ∘ p.parent) ρ (entries (leaves p c)) := by
  intro i g
  change g ∈ entries c (p.parent i) (p.parent (ρ.act i g)) ↔ _
  rw [p.respects]
  exact ht _ _

theorem Checks.uniform {T : Table G (Fin n)} (ht : Checks test (E ∘ p.parent) ρ T) :
    Uniform p T := by
  intro i j he g hg
  apply (ht j g).mpr
  rw [Function.comp_apply,← he]
  exact (ht i g).mp hg

theorem Checks.forget {T : Table G (Fin n)} (ht : Checks test (E ∘ p.parent) ρ T) :
    Checks test E σ (p.table T) := by
  apply Checks.parent _ _ _ _ ht
  intro a x
  constructor
  · intro hx
    exact ⟨tag p a,tag_parent p a,by simpa only [Function.comp_apply,tag_parent] using hx⟩
  rintro ⟨i,hi,hx⟩
  exact hi ▸ (show x ∈ E (p.parent i) from hx)

theorem table_compatible {T : Table G (Fin n)} (ht : Rectangle T) :
    Compatible σ (p.table T) :=
  ⟨fun {a b g} h => ((p.table_iff a T b g).mp h).1,parent_rectangle p _ ht⟩

end GI.LogSquared.Star
