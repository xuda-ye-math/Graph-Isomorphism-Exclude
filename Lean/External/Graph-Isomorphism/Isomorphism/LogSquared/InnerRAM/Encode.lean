module

public import Isomorphism.LogSquared.InnerRAM.Identify

@[expose] public section

/-! # Translating elements by the same product in another action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.StraightLine

namespace Encode

variable (a b : View) (s : List a.G) (t : List b.G) (x : a.G)

def script := circuit (s.map a.act) (a.act x)

def value := Evaluate.output t (script a s x)

theorem legal (eq : t.length = s.length) : LegalProgram t.length (script a s x) := by
  rw [eq,← List.length_map (f := a.act) (as := s)]
  exact (computed _ _).1

theorem same (hs : listGroup s = ⊤) :
    Evaluate.output s (script a s x) = x := by
  have e : a.act x ∈ listGroup (s.map a.act) := by
    rw [listGroup_map,hs,Subgroup.map_top]; exact ⟨x,rfl⟩
  obtain ⟨_,l,h⟩ := computed (s.map a.act) (a.act x)
  rw [target,ite_eq_left e] at h
  apply a.faithful
  rw [← Evaluate.output_map,Evaluate.output,script,h,List.getLastD_concat]

theorem yields (f : a.G →* b.G) (hs : listGroup s = ⊤) :
    value a b s (s.map f) x = f x :=
  (Evaluate.output_map s (script a s x) f).trans (congrArg f (same a s x hs))

theorem substitute {T : Type} [Group T] (f : a.G →* T) (g : b.G →* T)
    (hs : listGroup s = ⊤) (eq : t.map g = s.map f) :
    g (value a b s t x) = f x := by
  rw [value,← Evaluate.output_map,eq,Evaluate.output_map,same a s x hs]

theorem program {α : Type} {Γ : Context α} (a b : α → View)
    (s : ∀ i, List (a i).G) (t : ∀ i, List (b i).G)
    (x : ∀ i, (a i).G) (na : Num Γ (fun i => (a i).n)) (nb : Num Γ (fun i => (b i).n))
    (hs : PermList Γ (fun i => (s i).map (a i).act))
    (ht : PermList Γ (fun i => (t i).map (b i).act))
    (eq : ∀ i, (t i).length = (s i).length)
    (hx : Scan.Table Γ (fun i => (a i).act (x i))) :
    Scan.Table Γ (fun i => (b i).act (value (a i) (b i) (s i) (t i) (x i))) :=
  Evaluate.image_word b t (p := fun i => script (a i) (s i) (x i)) nb ht
    (fun i => legal _ _ _ _ _ (eq i)) (circuit_word na hs hx)

end Encode

end GI.LogSquared.InnerRAM
end
