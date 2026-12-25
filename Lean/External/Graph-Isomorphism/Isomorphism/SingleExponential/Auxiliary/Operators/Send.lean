module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Presented
public import Isomorphism.SingleExponential.Auxiliary.Site.Send
public import GIMachine.Auxiliary.SingleExponential.Operators.Child

@[expose] public section

/-!
# Sending a bounded two-unit request

Compute both correction tables from the parent action. Compress
the generators in the small permutation domain. Recover the original
label of each retained entry before evaluating its action matrix.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

open GI.Auxiliary.Projection Double
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

abbrev numbered {J : Type} [Group J] {d : ℕ} (π : J →* Perm d) :=
  (Ordered.number (Positions.numbers d)).permCongrHom.toMonoidHom.comp π

theorem compressed {α : Type} {Γ : Formula.Context α} (z : α → Double.Job)
    (hd : Num Γ (fun i => (z i).degree))
    (hg : PermList Γ (fun i => (z i).q.gens.map (z i).u)) :
    PermList Γ (fun i => (z i).listed.map (z i).u) :=
  Word.congr (hg.compressed hd) fun i =>
    congrArg (Codec.permutation (z i).degree).list.put
      (Window.compress_map (z i).u (z i).faithful (z i).read.D.correct groupMember_spec _)

namespace Presented

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G C V : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {B : ∀ i, Coefficients (K i) (G i) (C i)}
variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {s : α → ℕ} {u : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    (h : Presented Γ P b c u l)
variable [∀ i, Finite (V i)]
    {H J : ∀ i, Subgroup (G i)} [∀ i, DecidableEq (J i)]
    (w : ∀ i, H i ≤ (B i).σ.ker)
    (a : ∀ i, List (H i)) (top : ∀ i, listGroup (a i) = ⊤)
    (ha : PermList Γ (fun i => (a i).map ((u i).comp (H i).subtype)))
    (j : ∀ i, J i ≤ (B i).σ.ker)
    (comm : ∀ i, ∀ g ∈ J i, ∀ z ∈ H i, g*z = z*g)
    {d : α → ℕ} (π : ∀ i, J i →* Perm (d i)) (inj : ∀ i, Function.Injective (π i))
    (A : ∀ i, List (J i)) (gen : ∀ i, listGroup (A i) = ⊤)
    (pos : ∀ i, 0 < n i)
    (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))

include h ha hx hy

theorem send (hd : Num Γ (fun i => Fintype.card (Fin (d i))))
    (hg : PermList Γ (fun i => (A i).map (numbered (π i))))
    (v : EqualizerRAM.Convert Γ (fun i => numbered (π i)) (fun i => (u i).comp (J i).subtype)) :
    Read Γ (fun i => child (P i) (b i) (c i) (pos i) (w i) (a i) (top i) (j i)
      (comm i) (π i) (inj i) (A i) (gen i) (x i) (y i)) := by
  let z := fun i => child (P i) (b i) (c i) (pos i) (w i) (a i) (top i) (j i)
      (comm i) (π i) (inj i) (A i) (gen i) (x i) (y i)
  have left := h.display.right
  have right := h.display.omitted w a top (h.rows w a ha)
  have b' := h.display.read.source
  have labels := compressed z hd hg
  refine ⟨b'.prime,Num.const _ 1,?_,?_,?_,?_,?_,?_,?_,labels,?_⟩
  · exact (Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (Base.prime_table (p := p i)).symm
  · exact hx.congr fun i => (singleton_vector (b i) (x i)).symm
  · exact hy.congr fun i => (singleton_vector (b i) (y i)).symm
  · exact sub_table (C := fun i => (actionOver (ZMod (p i)) (P i).post).range) b' left.coeff
  · exact sub_data (C := fun i => (actionOver (ZMod (p i)) (P i).post).range) b' left.coeff
  · exact sub_table (C := fun i => algebraOver (ZMod (p i)) ((P i).omitted (w i))) b' right.coeff
  · exact sub_data (C := fun i => algebraOver (ZMod (p i)) ((P i).omitted (w i))) b' right.coeff
  let t : ∀ i, List (J i) := fun i => (z i).listed
  let f := fun i => ⇑((u i).comp (J i).subtype)
  let r := fun i => (t i).length
  have lifted := v.list t labels
  have hr := Atom.Probe.count (l := t) (f := f) lifted
  have he := Atom.Probe.entries (l := t) (f := f) lifted h.degree
  let g := fun z : Σ i, Fin (r i) => ((t z.1).get z.2).val
  have row := (h.liftFin r).atLabel g he
  apply series_word (f := fun i j => (z i).lift ((t i).get j)) hr
  exact ((b'.liftFin r).unpack _ row).congr fun e =>
    (Base.matrix (b e.1) ((P e.1).ρ.act (g e))).symm

end Presented
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
