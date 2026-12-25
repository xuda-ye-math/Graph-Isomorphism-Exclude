module

public import GIE.Pieces.Reindex

@[expose] public section

/-! # Using the next depth as a common comparison pool -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

open GIE.Lists

structure Directory (A : Cut n) (m : ℕ) where
  name : Fin n → Fin m
  unique : Function.Injective name

namespace Directory

variable (a : Directory A m) (d : Directory B m)

def select (i : Fin n) : Mark m :=
  fun k => A.first i ∧ ∃ x, (A.first x ∧ A.rim x = A.rim i) ∧ a.name x = k

theorem slot {i : Fin n} {x : A.Family i} (h : A.first i) :
    a.select i (a.name x) := ⟨h,x,x.2,rfl⟩

def number (h : A.first i) : A.Family i ≃ Subtype (a.select i) :=
  Equiv.ofBijective (fun x => ⟨a.name x,a.slot (x := x) h⟩)
    ⟨fun _ _ v => Subtype.ext (a.unique (congrArg Subtype.val v)),fun y => by
      obtain ⟨x,hx,l⟩ := y.2.2
      exact ⟨⟨x,hx⟩,Subtype.ext l⟩⟩

theorem empty (h : ¬A.first i) : IsEmpty (Subtype (a.select i)) :=
  ⟨fun z => h z.2.1⟩

def Ready (a : Directory A m) (T : Index m b) := ∀ i, A.first i → T.used (a.name i)

def Contains (a : Directory A m) (d : Directory B m) (T : Index m b) := ∀ i j, A.first i → B.first j →
  T.arrows (a.name i) (d.name j) = (A.child i).maps (B.child j) b

variable {a d} {T : Index m b} {r : Maps b}

theorem Ready.all (h : a.Ready T) (i k) (v : a.select i k) : T.used k := by
  obtain ⟨_,x,s,rfl⟩ := v
  exact h x s.1

theorem exact (f : a.Contains d T) (v : A.first i) (w : B.first j) :
    T.pairs (a.select i) (d.select j) r ↔
    ∃ e : A.Family i ≃ B.Family j, ∀ x, r ∈ (A.child x.val).maps (B.child (e x).val) b := by
  constructor
  · rintro ⟨e,h⟩
    let u := ((a.number v).trans e).trans (d.number w).symm
    refine ⟨u,fun x => ?_⟩
    rw [← f _ _ x.2.1 (u x).2.1]
    have l : d.name (u x) = (e (a.number v x)).val :=
      congrArg Subtype.val ((d.number w).apply_symm_apply _)
    rw [l]
    exact h (a.number v x)
  · rintro ⟨e,h⟩
    refine ⟨((a.number v).symm.trans e).trans (d.number w),fun z => ?_⟩
    obtain ⟨x,rfl⟩ := (a.number v).surjective z
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    change r ∈ T.arrows (a.name x) (d.name (e x))
    rw [f _ _ x.2.1 (e x).2.1]
    exact h x

theorem vacuous (T : Index m b) (v : ¬A.first i) (w : ¬B.first j) (r : Maps b) :
    T.pairs (a.select i) (d.select j) r := by
  let := a.empty v
  let := d.empty w
  exact ⟨Equiv.equivOfIsEmpty _ _,fun x => isEmptyElim x⟩

end Directory

end GIE.Pieces.Cut
