module

public import Isomorphism.LogSquared.InnerRAM.List

@[expose] public section

/-! # Checking the conjugation equations and selecting the first solution -/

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



namespace Ready

variable {α : Type} {Γ : Context α} {T : α → Test} (h : Ready Γ T)
include h

theorem hit (g : ∀ i, (T i).a.G) (hg : Scan.Table Γ (fun i => (T i).a.act (g i))) :
    Num Γ (fun i => bit ((T i).accepts (g i) = true)) := by
  let k := fun i => (T i).s.length
  let v := fun i => (T i).a
  let s := fun i => (T i).s
  have m : Num Γ k := Probe.length v s h.gens
  let r := fun j : Σ i, Fin (k i) => (T j.1).s.get j.2
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have x := Probe.read v s h.degree h.gens
  have a := h.translate inc r x
  have c := h.degree.liftFin k
  have b := (((hg.liftFin k).inv c).mul x c).mul (hg.liftFin k) c
  simp only [Test.accepts,decide_eq_true_eq]
  apply GI.RAM.First.Quartic.LabelScheme.bit_forall m
  apply (bit_isZero (a.distance_num b c)).congr
  intro j
  simp only [Scan.distance_eq,v,s,r,← map_inv,← map_mul,(T j.1).a.faithful.eq_iff]

theorem saved :
    PermList Γ (fun i => (T i).found.toList.map (T i).a.act) := by
  let a := fun i => (T i).a
  let s := fun i => (T i).choices
  let k := fun i => (s i).length
  exact Probe.find a s (fun i => (T i).accepts) h.degree h.choices
    ((h.lift k).hit (fun b => (s b.1).get b.2) (Probe.read a s h.degree h.choices))

theorem result :
    Scan.Table Γ (fun i => (T i).a.act (T i).result) :=
  Probe.defaultOne (fun i => (T i).a) (fun i => (T i).found) h.degree h.saved

end Ready

end GI.LogSquared.InnerRAM
end
