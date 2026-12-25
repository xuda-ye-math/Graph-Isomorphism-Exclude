module

public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.Quartic.Affine.Principal.Field
public import GIMachine.Quartic.Affine.Operators.End
public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Orbit comparisons for a single primitive label

Two images of the label agree exactly when the ratio of the group
elements commutes with the corresponding projection. The comparison
therefore needs one operator row and the original affine packet. The
remaining labels need no numbering of their own.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal.LabelStep

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic

section Algebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}
    {B : Subalgebra (ZMod p) (Module.End (ZMod p) M.V)}

theorem same (hd : M.action.Normalizes B) (b : Label B) (g j : M.G) :
    M.action.act (g * j⁻¹) * b.val.val = b.val.val * M.action.act (g * j⁻¹) ↔
      (M.action.onLabels hd).act b g = (M.action.onLabels hd).act b j := by
  let r := M.action.onLabels hd
  have he : M.action.onEnd.act (g * j⁻¹) b.val.val = b.val.val ↔ r.act b (g * j⁻¹) = b :=
    ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun z : Label B => z.val.val) h⟩
  rw [← M.action.conjugate_fixed, he, r.act_mul, ← r.act_eq_iff b (r.act b g) j, eq_comm]

theorem row_injective (M : GI.Vector.Affine.Frame.{0,0,0} p P d) :
    Function.Injective (Elimination.row M.coords.endomorphisms.tests) :=
  Codec.nat.list.injective.comp (values_injective M.coords.endomorphisms)

end Algebra

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {B : ∀ a, Subalgebra (ZMod (p a)) (Module.End (ZMod (p a)) (M a).V)}

theorem check (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hd : ∀ a, (M a).action.Normalizes (B a)) (b : ∀ a, Label (B a))
    (hb : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (b a).val.val)) :
    First.Affine.Chart.Seed.Matches Γ (fun a => (M a).action.onLabels (hd a)) b u := by
  intro β Δ e r hr g j hg hj
  have H := h.pull e r hr
  let T := fun z => (M (e z)).action.act (g z * (j z)⁻¹)
  let S := fun z => (b (e z)).val.val
  have hq : Scan.Table Δ (fun z => u (e z) (g z * (j z)⁻¹)) := by
    apply Word.congr (hg.mul (hj.inv H.degree) H.degree)
    intro z
    simp only [map_mul, map_inv]
  have hm := (H.evaluate (fun z => (v (e z)).faithful) (fun z => g z * (j z)⁻¹) hq).1
  have ht := H.endPack T hm
  have hs := hb.pull e r hr
  apply (equal_num (H.endMul T S ht hs) (H.endMul S T hs ht)).congr
  intro z
  apply congrArg bit
  exact propext ((row_injective (M (e z))).eq_iff.trans
    (same (hd (e z)) (b (e z)) (g z) (j z)))

variable [∀ a, Fintype (Label (B a))] [∀ a, DecidableEq (Label (B a))]
    [∀ a, DecidableEq (P a)]

theorem stabilizer (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hd : ∀ a, (M a).action.Normalizes (B a)) (b : ∀ a, Label (B a))
    (hc : Num Γ (fun a => Fintype.card (Label (B a))))
    (hb : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (b a).val.val)) :
    PermList Γ (fun a => ((M a).domain.reduce
      (Sift.stabilizerList ((M a).action.onLabels (hd a)) (b a) (M a).gens)).map (u a)) := by
  have ht := (QuarticProjection.Cyclic.transversal (ρ := fun a => (M a).action.onLabels (hd a))
    (x := b) (u := u) (fun a => (M a).gens) h.degree hc (check h v hd b hb) h.perms).2
  apply Word.congr (ht.compressed h.degree)
  exact fun a => congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (M a).domain (u a) (v a).faithful _).symm

end GI.RAM.First.Quartic.Inflation.Affine.Principal.LabelStep
