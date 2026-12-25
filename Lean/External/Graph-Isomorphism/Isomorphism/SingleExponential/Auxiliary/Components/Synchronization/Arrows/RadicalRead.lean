module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.RadicalRequest
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Fiber
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Offset
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.IdealRead
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Generator
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Radical
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement

@[expose] public section

/-!
# Reading a same-alphabet radical request

The generator image table uses the actual child permutation. The
target diagonal is obtained by conjugating the source diagonal by
the offset corrections. There is no search for an inner unit.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

open GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) {d : Hand}
    (A : ∀ i, (q i).DemandAt d)
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} (T : ∀ i, Fiber (A i) (c i) (N i) (k i))

omit [∀ i, DecidableEq (G i)] in
theorem FiberRead.centerWord (u : Listed Γ q d A) (f : FiberRead Γ q d A c N k T)
    (hk : ∀ i, 0 < k i) :
    Word Γ (fun i => vector (q i).ambient.2 (c i).val.val) := by
  let j := fun i => (⟨0, hk i⟩ : Fin (k i))
  have l := u.atRow (fun i => (T i).z (j i)) (f.atRow j (Num.const Γ 0))
  exact l.center.congr fun i => congrArg (fun z => vector (q i).ambient.2 z.val.val)
    ((T i).center (j i))

omit [∀ i, DecidableEq (G i)] in
private theorem rowBasis (u : Listed Γ q d A)
    (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val))
    (c : ∀ i, ((q i).side d).Center) (he : ∀ i, (A i).c (z i) = c i) :
    Subbasis Γ (fun i => ((q i).localBasis d (c i)).2)
      (fun i => IdealRows.space (ZMod (p i)) (rowIdeal (A i).rules (he i))) := by
  have e : (fun i => (A i).c (z i)) = c := funext he
  subst c
  have l := u.atRow z hz
  have b := (u.known.toView.localCorner d _ l.center).algebra
  exact radicalIdealSubbasis b l.kernel

theorem radicalRead (l : ∀ i, List (N i)) (τ : ∀ i, G i)
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion (c i))
    (hl : ∀ i, listGroup (l i) = ⊤) (hk : ∀ i, 0 < k i)
    (bound : ∀ i, k i ≤ 2 ^ (9 * Fintype.card (X i) + 1))
    (nonzero : ∀ i, Ring.jacobson ((A i).rules.K (A i).first) ≠ ⊥)
    (proper : ∀ i z, radicalAlgebra ((A i).rules.K z) ≠ ⊤)
    (u : Listed Γ q d A) (f : FiberRead Γ q d A c N k T)
    (hd : Num Γ (fun i => Fintype.card (X i)))
    (hg : PermList Γ (fun i => (l i).map ((q i).u.comp (N i).subtype)))
    (ht : Scan.Table Γ (fun i => (q i).u (τ i))) :
    Double.Read Γ (fun i => (radicalRequest (q i) (A i) (T i) (l i) (τ i)
      (fix i) (hl i) (hk i) (bound i) (nonzero i) (proper i)).job) := by
  let J := fun i => Radical.input (q i) (A i) (T i) (l i) (τ i) (hl i) (hk i)
  have b := (u.known.toView.localCorner d c (FiberRead.centerWord q A T u f hk)).algebra
  let z := fun i : Σ j, Fin (k j) => (T i.1).z i.2
  have hz := f.row (e := Sigma.fst) (Δ := Γ.bindFin k) ⟨some, fun _ _ => rfl⟩
    Sigma.snd (Num.finIndex Γ k)
  let he := fun i : Σ j, Fin (k j) => (T i.1).center i.2
  have a := rowBasis (α := Σ j, Fin (k j)) (fun i => q i.1) (fun i => A i.1)
    (u.liftFin k) z hz (fun i => c i.1) he
  have hv := (u.liftFin k).offset z hz (fun i => c i.1) he (fun i => τ i.1) (Word.liftFin ht k)
  have h : IdealJob.Visible Γ J :=
    ⟨⟨b, f.count⟩, hd, hg, f.action.list hd l hg, IdealRAM.generator (b.liftFin k) a,
      IdealRAM.conjugate (b.liftFin k) a
        (fun i => offset (A i.1).rules (he i) (τ i.1)) hv⟩
  exact h.read

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
