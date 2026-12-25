module

public import Isomorphism.LogSquared.TupleRAM.Arms

@[expose] public section

/-! # Testing the family tag and joining the two ladder endpoints -/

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

def kind {F : Type} {k : ℕ} : Models.Tag F k → ℕ
  | .sl => 0
  | .sp => 1
  | .su => 2
  | .quad _ => 3

theorem select {P : α → Prop} (h : Num Γ (fun i => bit (P i)))
    (u : ClassPlay.Access (Γ.reindex (@Subtype.val α P)) (fun i => t i.val))
    (v : ClassPlay.Access (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => t i.val)) :
    ClassPlay.Access Γ t :=
  ⟨ClassPlay.join h u.1 v.1,ClassPlay.both h u.2 v.2⟩

namespace Winner

variable (w : Winner Γ t z)
include w

theorem kind_test (k : ℕ) : Num Γ (fun i => bit (kind (z i).2 = k)) := by
  apply tag_cases (u := fun i => Format.ofTrial (z i).1)
    (m := fun i => (z i).1.val.m) (t := fun i => (z i).2)
    w.tag (fun _ x => RAM.ones (bit (kind x = k)))
  · exact Word.const Γ (RAM.ones (bit (0 = k)))
  · exact Word.const Γ (RAM.ones (bit (1 = k)))
  · exact Word.const Γ (RAM.ones (bit (2 = k)))
  · exact Word.const Γ (RAM.ones (bit (3 = k)))

theorem restrict (P : α → Prop) :
    Winner (Γ.reindex (@Subtype.val α P)) (fun i => t i.val) (fun i => z i.val) :=
  w.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩

end Winner

end GI.LogSquared.Wide.Wire.TuplePlay
end
