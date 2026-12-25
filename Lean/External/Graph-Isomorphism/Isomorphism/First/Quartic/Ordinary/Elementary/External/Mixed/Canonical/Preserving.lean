module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Tests

@[expose] public section

/-!
# Computing the kernel in the original coefficient basis
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

open Formula GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite


variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x) (l : ∀ i, List (x i).N.V)
    (hl : Word Γ (fun i => (x i).rows (l i)))

include h hl

theorem preserving :
    Word Γ (fun i => Elimination.rows (scalarCoord (x i)).tests
      (preservingRows (x i).N.a (x i).b (l i))) := by
  let m := fun i => (x i).N.m
  let cs := fun i => tests (x i) (l i)
  let ds := fun i => (scalarCoord (x i)).tests
  have width : Num Γ (fun i => (cs i).length) :=
    ((Span.entries h hl).count.mul h.n).congr fun i => (preservationTests_length ..).symm
  have width' := Nonunit.basis_width (fun i => (x i).N.a) h.m
  have h₀ := Nonunit.basis_rows (fun i => (x i).N.a) h.prime h.m
  have hf := Nonunit.basis_row (p := fun z : Σ i, Fin (m i) => (x z.1).B.p)
    (V := fun z => (x z.1).N.C) (n := fun z => m z.1)
    (fun z => (x z.1).N.a) Sigma.snd (h.prime.liftFin m) (h.m.liftFin m) (Num.finIndex Γ m)
  have hc := testAt (h.liftFin m) (fun z => l z.1) (hl.liftFin m)
    (fun z => (x z.1).N.a z.2) hf
  have hs := columns (W := fun i => (x i).N.C) (fun i => (x i).N.a) h.m cs (fun _ => id) hc
  have hs' : Word Γ (fun i => Elimination.rows (cs i) (scalarCoord (x i)).gens) :=
    hs.congr fun i => congrArg (Elimination.rows (cs i)) (List.map_id _)
  exact Elimination.kernel_with cs ds (fun i => (scalarCoord (x i)).gens) h.prime width width' hs' h₀

omit h hl in
theorem internal {p : α → ℕ} [∀ i, Fact (p i).Prime] {W : α → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module (ZMod (p a)) (W a)]
    {U : ∀ a, Submodule (ZMod (p a)) (W a)} {s : ∀ i, List (W i)}
    (hs : ∀ i, rowSpan (ZMod (p i)) (s i) = U i)
    {f : ∀ i, W i → Bits} (v : Archive.Visible Γ f s) :
    Archive.Visible Γ (fun i y => f i y.val) (fun i => internalRows (s i) (hs i)) := by
  apply Archive.Records.congr v
  intro i
  rw [← internalRows_val (s i) (hs i),List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

