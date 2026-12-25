module

public import Isomorphism.LogSquared.TupleRAM.Winner

@[expose] public section

/-! # Installing each of the four searches from the winning family -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay PowerPlay CosetPlay
variable {t : α → Tag} {z : ∀ i, Models.Answer (target (t i)).rows.length}

namespace Winner
variable (w : Winner Γ t z)
include w

theorem special (h : ∀ i, (z i).2 = .sl) : ClassPlay.Access Γ t := by
  have hm := fun i => dimension (z i).1
  exact identified w.site (w.space.specialTable hm) (paired_known w.space hm)
    (w.change (fun _ => .sl) h)

theorem symplectic (h : ∀ i, (z i).2 = .sp) : ClassPlay.Access Γ t := by
  let p := fun i => alternating (Format.ofTrial (z i).1) ((z i).1.val.m/2)
  have v := trial_symplectic (target_ready w.site) (j := fun i => (z i).1) w.given
  exact polarized (p := p) w.site v (w.change (fun _ => .sp) h)

theorem unitary (h : ∀ i, (z i).2 = .su) : ClassPlay.Access Γ t := by
  let p := fun i => hermitian (Format.ofTrial (z i).1) (z i).1.val.m
    ((z i).1.val.p ^ ((z i).1.val.a/2))
  have v := trial_unitary (target_ready w.site).rows.count (fun i => (z i).1) w.given
  exact polarized (p := p) w.site v (w.change (fun _ => .su) h)

theorem orthogonal (h : ∀ i, (z i).2 = .quad (payload (b := Format.ofTrial (z i).1) (z i).2)) :
    ClassPlay.Access Γ t := by
  let b := fun i => Format.ofTrial (z i).1
  let m := fun i => (z i).1.val.m
  let A := fun i => payload (b := b i) (z i).2
  let p := fun i => TuplePlay.quadratic (b i) (A i)
  have g := grid_payload (u := b) (m := m) (t := fun i => (z i).2) w.space w.tag
  have v := g.orthogonal w.space (fun i => dimension (z i).1)
  exact polarized (p := p) w.site v (w.change (fun i => .quad (A i)) h)

end Winner

end GI.LogSquared.Wide.Wire.TuplePlay
end
