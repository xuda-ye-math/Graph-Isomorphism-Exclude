module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionVisible
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame

@[expose] public section

/-!
# Numbering the subgroup returned by the projective test
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Correction

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Coordinates

namespace Task

variable (z : Task) (b : z.Hit)

abbrev localAct := z.act.comp b.S.subtype

def frame : Solvable.Frame where
  p := z.p
  P := z.P
  N := b.frame z.e z.Y z.B
  n := z.m
  e := z.number
  order := z.order

theorem act_eq : (z.frame b).act = z.localAct b :=
  congrArg (fun f : z.H →* Perm z.m => f.comp b.S.subtype) z.numbered

theorem gens_eq : (z.frame b).N.gens.map (z.localAct b) = b.coset.generators.map z.act := by
  change (asMembers _ _ rfl).map (fun g => z.act g.val) = _
  rw [asMembers,List.map_map]
  exact List.attach_map_val

abbrev job : Solvable.Job := ⟨z.frame b,b.equation z.e z.Y z.B⟩
abbrev step (g : b.S) := b.multiplier z.e g
abbrev shift := ratio z.e z.left b.target

end Task

structure Presented {α : Type} (Γ : Context α) (z : α → Task)
    (r : ∀ i, (z i).Reading) (b : ∀ i, (z i).Hit) : Prop where
  visible : Visible Γ z r
  gens : PermList Γ (fun i => (b i).coset.generators.map (z i).act)
  rep : Scan.Table Γ (fun i => (z i).act (b i).coset.rep)

namespace Presented

variable {α : Type} {Γ : Context α} {z : α → Task}
    {r : ∀ i, (z i).Reading}
    {b : ∀ i, (z i).Hit}
variable (h : Presented Γ z r b)
include h

theorem liftFin (n : α → ℕ) :
    Presented (Γ.bindFin n) (fun y => z y.1) (fun y => r y.1) (fun y => b y.1) :=
  ⟨h.visible.liftFin n,Word.liftFin h.gens n,h.rep.liftFin n⟩

theorem generators :
    PermList Γ (fun i => ((z i).frame (b i)).N.gens.map ((z i).localAct (b i))) :=
  Word.congr h.gens fun i => congrArg (Codec.permutation _).list.put ((z i).gens_eq _).symm

theorem multiplier (g : ∀ i, (b i).S)
    (hg : Scan.Table Γ (fun i => (z i).localAct (b i) (g i))) :
    Word Γ (fun i => (z i).word ((z i).step (b i) (g i))) := by
  have hw := (h.visible.observe id id (fun _ _ => rfl) (fun i => (g i).val) hg).1
  exact h.visible.scalar (fun i => (b i).nonzero) _
    (fun i => (z i).ρ.act (g i).val (z i).left) hw
    (fun i => (b i).action (z i).e (g i))

theorem target : Word Γ (fun i => (z i).word ((z i).shift (b i))) := by
  have hg : Scan.Table Γ (fun i => (z i).act (b i).coset.rep⁻¹) := by
    apply Word.congr (h.rep.inv h.visible.degree)
    intro i
    simp only [map_inv]
  have hw := (h.visible.observe id id (fun _ _ => rfl) (fun i => (b i).coset.rep⁻¹) hg).2
  exact h.visible.scalar (fun i => (b i).nonzero) _ (fun i => (b i).target) hw
    (fun i => (b i).target_eq (z i).e)

end Presented
end GI.RAM.First.Quartic.Inflation.Affine.Correction
