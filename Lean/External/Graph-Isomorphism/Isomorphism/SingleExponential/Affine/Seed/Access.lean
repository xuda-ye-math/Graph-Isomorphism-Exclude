module

public import Isomorphism.SingleExponential.Affine.Seed.Lift
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# One homogeneous comparison over the natural chart

A source comes from the displacement of an inverse row representative.
The target includes both its linear image and displacement. Both rows
are reduced modulo the same fixed space and homogenized with scalar one.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.RAM.Auxiliary.SingleExponential GI.SingleExponential
open scoped GI.Auxiliary.Scalar

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, GI.Vector.Affine.Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

include h hx

theorem sourceColumn (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Elimination.rows (probes (w a)) [(source (w a) (j a),1)]) := by
  let z := fun a => offset (w a) (j a) 1
  have hi : Scan.Table Γ (fun a => u a (1 : (M a).G)) :=
    Word.congr (Scan.Table.identity h.degree)
      (fun a => congrArg (Codec.permutation _).put (map_one (u a)).symm)
  have hv := h.offsetWord hx j hj (fun _ => 1) hi
  apply (Elimination.singleton (h.column hx (fun a => project (w a) (z a)) (fun _ => 1)
    (h.projectOne hx z hv) (Coeff.one hx.prime))).congr
  intro a
  have e := source_eq (w a) (j a) 1
  rw [RightAction.act_one] at e
  rw [show source (w a) (j a) = project (w a) (z a) from e]

theorem targetColumn (k : ∀ a, (w a).Row) (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Elimination.rows (probes (w a)) [(target (w a) (k a),1)]) := by
  let z := fun a => aim (w a) (k a)
  apply (Elimination.singleton (h.column hx (fun a => project (w a) (z a)) (fun _ => 1)
    (h.projectOne hx z (h.aimWord hx k hk)) (Coeff.one hx.prime))).congr
  intro a
  rw [show target (w a) (k a) = project (w a) (z a) from target_eq _ _]

variable {C : ∀ a, (w a).Chart (Origin (w a))}
    (hc : Presented Γ u x w C)
    (hw : Num Γ (fun a => workScale (d a)))
    (hd : ∀ a, (C a).n ≤ d a)

include hc hw hd

theorem lineAccess (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Access Γ (fun a => lineJob (w a) (C a) (source (w a) (j a)) (target (w a) (k a))) := by
  have hg := h.lineGenerators hc
  have hm := (h.dimension hx).add (Num.const Γ 1)
  refine ⟨hc.1,hc.1.congr (fun a => (Fintype.card_fin _).symm),⟨_,hw,?_⟩,hg,?_,
    Scalar.visible hx.prime,hm,h.sourceColumn hx j hj,h.targetColumn hx k hk,?_,?_⟩
  · intro i
    change 2^Fintype.card (Fin (C i).n) ≤ _
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (hd i)
  · exact Word.congr hg fun a =>
      (Scalar.ordered (((w a).localGens (Origin (w a))).map (C a).map.rangeRestrict)
        (C a).map.range.subtype).symm
  · intro β Δ e r hr i s _ hs
    exact Scalar.coefficient (V := fun a => localSpace (w (e a)) × ZMod (p (e a)))
      (n := fun a => rank (w (e a)) + 1)
      (fun a => (w (e a)).columnBasis (Origin (w (e a)))) i s
      (hx.prime.pull e r hr) (hm.pull e r hr) hs
  · intro β Δ e r hr g s hg hs
    exact (h.pull e r hr).liftedColumn (hx.pull e r hr) (hc.pull e r hr) g s hg hs

theorem viaImage (aux : Solver) (ha : Physical aux)
    (j k : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Meet.tag (((C a).viaImage aux (source (w a) (j a))
      (target (w a) (k a))).answer)) :=
  ha (h.lineAccess hx hc hw hd j k hj hk)

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
