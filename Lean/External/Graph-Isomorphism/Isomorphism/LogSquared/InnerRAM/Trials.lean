module

public import Isomorphism.LogSquared.InnerRAM.Encode
public import GIMachine.First.Atom.Probe.Trials

@[expose] public section

/-! # One moving orbit suffices to recover an inner conjugator -/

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



structure Test where
  a : View
  [simple : IsSimpleGroup a.G]
  s : List a.G
  generated : listGroup s = ⊤
  change : a.G → a.G

attribute [instance] Test.simple

namespace Test

variable (T : Test)

def solves (g : T.a.G) := ∀ r, T.change r = g⁻¹ * r * g

def line (x y : T.a.X) :=
  (GI.Sift.orbitReps T.a.D.ρ x T.s).map (fun r =>
    (T.a.D.ρ.act x r,T.a.D.ρ.act y (T.change r)))

def attempt (x y : T.a.X) := T.a.D.seek (T.line x y) T.s 1

theorem moving : ∃ x, T.a.D.ρ.stabilizer x ≠ ⊤ := by
  by_contra! h
  obtain ⟨g,hg⟩ := exists_ne (1 : T.a.G)
  apply hg
  apply T.a.D.faithful
  rw [map_one]
  apply Equiv.ext
  intro x
  exact (T.a.D.ρ.mem_stabilizer x g⁻¹).mp (by rw [h]; exact Subgroup.mem_top _)

theorem faithful_orbit (x : T.a.X) (hx : T.a.D.ρ.stabilizer x ≠ ⊤)
    (g f : T.a.G) (h : ∀ r, T.a.D.ρ.act (T.a.D.ρ.act x r) g =
      T.a.D.ρ.act (T.a.D.ρ.act x r) f) : g = f := by
  let K := T.a.D.ρ.stabilizer x
  have k : K.normalCore = ⊥ :=
    K.normalCore_normal.eq_bot_or_eq_top.resolve_right
      (fun e => hx (top_unique (e.symm.le.trans K.normalCore_le)))
  have u : g*f⁻¹ ∈ K.normalCore := by
    intro a
    apply (T.a.D.ρ.mem_stabilizer _ _).mpr
    simp only [T.a.D.ρ.act_mul,h a,T.a.D.ρ.act_inv]
  rw [k,Subgroup.mem_bot,mul_inv_eq_one] at u
  exact u

theorem reached (g : T.a.G) (h : T.solves g) (x : T.a.X) :
    g ∈ T.a.D.target T.s 1 (T.line x (T.a.D.ρ.act x g)) := by
  constructor
  · change g * (1 : T.a.G)⁻¹ ∈ listGroup T.s
    rw [T.generated]; exact Subgroup.mem_top _
  intro p hp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  dsimp only
  rw [h,← T.a.D.ρ.act_mul,← T.a.D.ρ.act_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

theorem hit (g : T.a.G) (h : T.solves g)
    (x : T.a.X) (hx : T.a.D.ρ.stabilizer x ≠ ⊤) :
    T.attempt x (T.a.D.ρ.act x g) = some g := by
  have good := T.reached g h x
  have seek := T.a.D.seek_correct T.s 1 (T.line x (T.a.D.ρ.act x g))
  obtain ⟨y,hy⟩ := seek.2 g good
  have saved := seek.1 y hy
  suffices e : g = y from hy.trans (congrArg some e.symm)
  apply T.faithful_orbit x hx
  intro r
  obtain ⟨t,ht,e⟩ := GI.Sift.orbitReps_complete T.a.D.ρ x T.s
    (g := r) (by rw [T.generated]; exact Subgroup.mem_top _)
  have mem : (T.a.D.ρ.act x t,T.a.D.ρ.act (T.a.D.ρ.act x g) (T.change t)) ∈
      T.line x (T.a.D.ρ.act x g) := List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [← e]
  exact (good.2 _ mem).trans (saved.2 _ mem).symm

end Test

end GI.LogSquared.InnerRAM
end
