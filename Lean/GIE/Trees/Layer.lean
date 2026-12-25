module

public import GIE.Cores.Program

@[expose] public section

/-! # A whole depth occupies at most one slot per vertex on each side -/

noncomputable section
namespace GIE.Trees

open GI GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv

variable {n b t k : ℕ} {x i j : Fin n}

structure Ink (n : ℕ) where
  graph : SimpleGraph (Fin n)
  color : Fin n → Bits

@[ext] structure Area (n : ℕ) where
  part : Mark n
  mark : Mark n
  sub : mark ≤ part

namespace Area

def blank (n : ℕ) : Area n := ⟨fun _ => False,fun _ => False,le_rfl⟩

def all (n : ℕ) : Area n := ⟨fun _ => True,fun _ => False,fun _ _ => trivial⟩

def draw (a : Area n) (G : Ink n) : Piece n :=
  ⟨G.graph,G.color,a.part,a.mark,a.sub⟩

def hull (a : Area n) (G : Ink n) (b t k : ℕ) := route (a.draw G) b t k

def interior (a : Area n) (x : Fin n) := a.part x ∧ ¬a.mark x

def size (a : Area n) := amount a.part

def take (P : Piece n) : Area n := ⟨P.inside,P.mark,P.sub⟩

theorem from_rest {a : Area n} {G : Ink n} (h : (a.hull G b t k).rest x) :
    a.interior x := ⟨h.1,fun r => h.2 ((a.hull G b t k).seed _ r)⟩

end Area

abbrev Layer (n : ℕ) := Fin n → Area n

namespace Layer

variable (G : Ink n) (b t k : ℕ) (s : Layer n)

def root (n : ℕ) : Layer n := fun i =>
  if i.val = 0 then Area.all n else Area.blank n

def disjoint (s : Layer n) :=
  ∀ ⦃i j x⦄, (s i).interior x → (s j).interior x → i = j

theorem start (n : ℕ) : disjoint (root n) := by
  intro i j x a d
  have z (y : Fin n) (r : (root n y).interior x) : y.val = 0 := by
    by_contra h
    exact (show False from (show (Area.blank n).interior x by simpa [root,h] using r).1).elim
  exact Fin.ext ((z i a).trans (z j d).symm)

def parent (i j : Fin n) := ((s i).hull G b t k).first j

def child (i j : Fin n) := Area.take (((s i).hull G b t k).child j)

def descend : Layer n := fun j =>
  ⟨fun x => ∃ i, parent G b t k s i j ∧ (child G b t k s i j).part x,
   fun x => ∃ i, parent G b t k s i j ∧ (child G b t k s i j).mark x,by
    rintro x ⟨i,w,c⟩
    exact ⟨i,w,(child G b t k s i j).sub x c⟩⟩

variable {G b t k s}

theorem unique (a : disjoint s) (u : parent G b t k s i x) (v : parent G b t k s j x) : i = j :=
  a (Area.from_rest u.1) (Area.from_rest v.1)

theorem get (a : disjoint s) (h : parent G b t k s i j) :
    descend G b t k s j = child G b t k s i j := by
  have f : (descend G b t k s j).part = (child G b t k s i j).part := by
    ext x
    exact ⟨fun ⟨_,w,c⟩ => unique a w h ▸ c,fun c => ⟨i,h,c⟩⟩
  have g : (descend G b t k s j).mark = (child G b t k s i j).mark := by
    ext x
    exact ⟨fun ⟨_,w,c⟩ => unique a w h ▸ c,fun c => ⟨i,h,c⟩⟩
  exact Area.ext f g

theorem keep (a : disjoint s) : disjoint (descend G b t k s) := by
  rintro i j x h g
  obtain ⟨u₀,v,_⟩ := h.1
  obtain ⟨l,u,_⟩ := g.1
  rw [get a v] at h
  rw [get a u] at g
  have f : ((s u₀).hull G b t k).field i x := by rw [← Cut.child_interior]; exact h
  have r : ((s l).hull G b t k).field j x := by rw [← Cut.child_interior]; exact g
  obtain rfl := a (Area.from_rest f.1) (Area.from_rest r.1)
  exact f.2.symm.trans r.2

end Layer

end GIE.Trees
