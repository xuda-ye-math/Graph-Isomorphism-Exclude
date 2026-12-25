module

public import GIMachine.Quartic.Affine.Change.Returned

@[expose] public section

/-!
# Constructing the residual affine packet

The packet is reconstructed from the successful projected coset and
the parent packet. The solution-set equation is used by the abstract
residual problem to justify the subgroup restriction and target.
It requires no additional field on the wire.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem assemble (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows))
    (b : ∀ a, GeneratorCoset (M a).G)
    (hb : ∀ a, (b a).solutions = ((x a).quotient (C a)).solutions)
    (hl : Image.PermList Γ (fun a => (b a).generators.map (u a)))
    (hf : Word Γ (fun a =>
      Elimination.rows (M a).coords.tests ((b a).generators.map (x a).f)))
    (hm : Word Γ (fun a => matrices ((C a).lower.restrict (b a).generators)))
    (ht : Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).offset (b a).rep))) :
    Data Γ (M := fun a => (C a).lower.restrict (b a).generators)
      (fun a => (u a).comp (listGroup (b a).generators).subtype)
      (fun a => (x a).residual (C a) (b a) (hb a)) := by
  refine ⟨h.prime,h.degree,?_,?_,?_,?_,hm,?_⟩
  · exact h.width.congr fun a => ((M a).coords.cut_lengths (C a).rows).2.2.1.symm
  · refine Word.congr hl (fun a => ?_)
    exact congrArg (Codec.permutation (m a)).list.put
      (members_map (C a) (b a).generators (u a)).symm
  · exact hc.congr fun a => (inside_basis (M a).coords (C a).rows).symm
  · exact hf.congr fun a => (restricted_offsets (C a) (x a) (b a) (hb a)).symm
  · exact ht.congr fun a => (restricted_target (C a) (x a) (b a) (hb a)).symm

theorem residual_data (E : Evaluates) (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows))
    (hu : ∀ a, Function.Injective (u a)) (b : ∀ a, GeneratorCoset (M a).G)
    (hb : ∀ a, (b a).solutions = ((x a).quotient (C a)).solutions)
    (hw : Word Γ (fun a => (Payload.cosetCodec (m a)).put ((b a).project (u a)))) :
    Data Γ (M := fun a => (C a).lower.restrict (b a).generators)
      (fun a => (u a).comp (listGroup (b a).generators).subtype)
      (fun a => (x a).residual (C a) (b a) (hb a)) := by
  obtain ⟨hl,hr⟩ := parts h b hw
  obtain ⟨hf,hm⟩ := generated E h C hc hu (fun a => (b a).generators) hl
  have ht := offset E h hu (fun a => (b a).rep) hr
  exact assemble h C hc b hb hl hf hm ht

theorem residual_of (E : Evaluates) (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows))
    (hu : ∀ a, Function.Injective (u a)) (b : ∀ a, GeneratorCoset (M a).G)
    (hb : ∀ a, (b a).solutions = ((x a).quotient (C a)).solutions)
    (hw : Word Γ (fun a => (Payload.cosetCodec (m a)).put ((b a).project (u a)))) :
    Word Γ (fun a => packet (M := (C a).lower.restrict (b a).generators)
      ((u a).comp (listGroup (b a).generators).subtype)
      ((x a).residual (C a) (b a) (hb a))) :=
  (residual_data E h C hc hu b hb hw).write

end GI.RAM.First.Quartic.Inflation.Affine.Change
