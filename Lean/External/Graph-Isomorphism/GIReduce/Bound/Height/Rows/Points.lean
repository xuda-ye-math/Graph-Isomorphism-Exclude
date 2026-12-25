module

public import GIReduce.Bound.Height.Rows.Action
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# Active positions and their displayed points

The first stage uses all simple factors except the late alternating
ones. The second stage uses exactly the late factors. Every alphabet
is computed in the exposed simple permutation group.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute GI.Faithful.Rows GI.Simple Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool) (x : F.Axis)

noncomputable def atomGens := (F.filtration x.1).roots.map ((F.factors x.1).p x.2)

theorem atom_generated : listGroup (F.atomGens x) = ⊤ := by
  rw [atomGens,listGroup_map,(F.filtration _).roots_eq,
    Subgroup.map_top_of_surjective _ ((F.factors _).onto _)]

theorem atom_embeds : EmbedsSym d (F.Atom x) := by
  have h : GammaHat d (F.Part x.1) := j.classBound.subgroup _
  have ht : GammaHat d (GI.Height.terminal (F.Part x.1)) := h.subgroup _
  let e := F.witnessEnumeration x.1
  have ho := (F.filtration x.1).projection_onto (F.localOnto x.1)
  exact (GammaHat.of_surjective _ (e.coordinate_onto ho x.2) ht).simple

noncomputable def alphabet : Alphabet (F.Atom x) :=
  Alphabet.compute _ (F.atom_generated x) ((F.factors x.1).item x.2).domain

theorem alphabet_bound {c : ℕ} (hc : ExceptionalOrder.{0} d c) :
    (F.alphabet x).points.length ≤ (Scales.mk d).P ^ sparseExponent c 0 :=
  (F.alphabet x).size hc (F.atom_embeds x)

abbrev Active := {x : F.Axis // F.axisLate x = b}
abbrev Mark := Σ x : F.Active b, (F.alphabet x.val).Index

noncomputable def activeMove (g : j.cover.group) (a : F.Active b) : F.Active b :=
  ⟨F.axisMove g a.val,(F.axisLate_move g a.val).trans a.property⟩

noncomputable def activeSlots : j.cover.group →* Equiv.Perm (F.Active b) :=
  MonoidHom.mk' (fun g => (F.axes g).subtypePerm
    (p := fun x => F.axisLate x = b) (fun x =>
      iff_of_eq (congrArg (· = b) (F.axisLate_move g x))))
    (fun g h => Equiv.ext fun x => Subtype.ext (F.axisMove_mul g h x.val))

theorem active_apply (g : j.cover.group) (a : F.Active b) :
    F.activeSlots b g a = F.activeMove b g a := rfl

noncomputable def shift (g : j.cover.group) (p : F.Mark b) : F.Mark b :=
  ⟨F.activeMove b g p.1,(F.alphabet p.1.val).transport _ (F.axisIso g p.1.val) p.2⟩

def signal (p : F.Mark b) : Set F.Total :=
  {w | F.axisMap p.1.val w ∈ (F.alphabet p.1.val).points.get p.2}

theorem signal_shift (g : j.cover.group) (p : F.Mark b) (w : F.Total) :
    MulAut.conjNormal g w ∈ F.signal b (F.shift b g p) ↔ w ∈ F.signal b p := by
  let e := F.axisIso g p.1.val
  change F.axisMap (F.axisMove g p.1.val) (MulAut.conjNormal g w) ∈
    (F.alphabet (F.axisMove g p.1.val)).points.get
      ((F.alphabet p.1.val).transport _ e p.2) ↔ _
  rw [← F.axisIso_map,Alphabet.transported]
  exact Finset.mem_map' e.toEquiv.toEmbedding

theorem mark_eq {p q : F.Mark b} (hp : p.1 = q.1)
    (he : F.signal b p = F.signal b q) : p = q := by
  obtain ⟨a,i⟩ := p
  obtain ⟨c,l⟩ := q
  change a = c at hp
  subst c
  refine congrArg (Sigma.mk a) ((F.alphabet a.val).nodup.injective_get ?_)
  ext t
  obtain ⟨w,rfl⟩ := F.axis_onto a.val t
  exact Set.ext_iff.mp he w

end GI.Faithful.Ordinary.Frame
