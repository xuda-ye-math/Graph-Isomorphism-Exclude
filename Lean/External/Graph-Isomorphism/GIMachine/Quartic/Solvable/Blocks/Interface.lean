module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Decision

@[expose] public section

/-!
# Numbered primitive labels for the solvable decomposition

The chosen order agrees with the output of label enumeration.  A generator
acts through its permutation of the labels.  For each label the input also
supplies its action on the spanning rows of the current vector space.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

structure Labels where
  F : Frame
  B : Subalgebra (ZMod F.p) (Module.End (ZMod F.p) F.N.V)
  [finite : Finite B]
  [fin : Fintype (Label B)]
  [eq : DecidableEq (Label B)]
  [nontrivial : Nontrivial (Label B)]
  stable : F.N.action.Normalizes B
  xs : List (Label B)
  full : ∀ x, x ∈ xs
  k : ℕ
  e : Label B ≃ Fin k
  order : xs.map e = List.finRange k

attribute [instance] Labels.finite Labels.fin Labels.eq Labels.nontrivial

namespace Labels

variable (L : Labels)

abbrev ρ := L.F.N.action.onLabels L.stable

def act := L.e.permCongrHom.toMonoidHom.comp L.ρ.toPerm

def rows := Codec.nat.list.list.list.put (L.xs.map fun b => (L.F.N.partRows b).map L.F.values)

def first := L.xs.head (labels_nonempty L.xs L.full Fintype.one_lt_card)

def test := L.F.N.transitiveTest L.stable L.first L.xs

theorem test_iff : L.test ↔ L.ρ.Transitive :=
  L.F.N.transitiveTest_iff L.stable L.first L.xs L.full

def choice : L.F.N.Decision :=
  if ht : L.test then L.F.N.blockChoice L.stable L.xs L.full (L.test_iff.mp ht)
  else .cut (L.F.N.orbitCut L.stable L.first (mt L.test_iff.mpr ht))

end Labels

variable {α β : Type} {Γ : Context α} {Δ : Context β}

structure Input (Γ : Context α) (L : α → Labels) : Prop where
  data : Data Γ (fun a => (L a).F)
  size : Num Γ (fun a => (L a).k)
  action : PermList Γ (fun a => (L a).F.N.gens.map (L a).act)
  rows : Word Γ (fun a => (L a).rows)

theorem Input.pull {L : α → Labels} (h : Input Γ L) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i y, Δ.val (r i) y = Γ.val i (e y)) : Input Δ (fun y => L (e y)) :=
  ⟨h.data.pull e r hr, h.size.pull e r hr, Word.pull h.action e r hr, h.rows.pull e r hr⟩

theorem Input.reindex {L : α → Labels} (h : Input Γ L) (e : β → α) :
    Input (Γ.reindex e) (fun y => L (e y)) := h.pull e id (fun _ _ => rfl)

def Available : Prop :=
  ∀ {α : Type} {Γ : Context α} {L : α → Labels}, Input Γ L →
    Word Γ (fun a => (L a).F.decision (L a).choice)

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks
