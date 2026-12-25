module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilDisplay
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.DerivedInput

@[expose] public section

/-!
# Replaying the motion on the argument of a pencil

A label first locates the source child of each destination. Apply
the corrected pullback of the inverse label to that source block,
using the original ordered corner bases at both endpoints.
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
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

namespace Pencil

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, (q i).DemandAt d}
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} {T : ∀ i, Fiber (A i) (c i) (N i) (k i)}
    {B : ∀ i, Pencils (A i) (Fintype.card (X i))}

omit [∀ i, Finite (W i)] in
private theorem changeCorner (t v : ∀ i, ((q i).side d).Center) (e : ∀ i, t i = v i)
    (x : ∀ i, Corner (t i))
    (h : Word Γ (fun i => vector ((q i).localBasis d (t i)).2 (x i))) :
    Word Γ (fun i => vector ((q i).localBasis d (v i)).2
      (eqAlg (F := ZMod (p i)) (e i) (x i))) := by
  have a : t = v := funext e
  subst v
  exact h

theorem Layout.Read.linear {a : α → Layout} (h : Layout.Read Γ a)
    (m : ∀ i, (a i).D →ₗ[ZMod (a i).p] (a i).D)
    (out : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ x : ∀ i, (a (e i)).D, Word Δ (fun i => vector (a (e i)).d (x i)) →
        Word Δ (fun i => vector (a (e i)).d (m (e i) (x i)))) :
    Map Γ (fun i => (a i).d) (fun i => (a i).d) m := by
  let n := fun i => (a i).length
  refine ⟨h.space, h.space, h.space.collect _ _ ?_⟩
  exact out (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some, fun _ _ => rfl⟩
    (fun z => (a z.1).d z.2) ((h.space.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

namespace Display

variable (u : Display Γ q d A B) (f : FiberRead Γ q d A c N k T)
include u f

theorem transport (g : ∀ i, N i) (hg : Scan.Table Γ (fun i => (q i).u (g i).val))
    (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) (x : ∀ i, Corner (c i))
    (hx : Word Γ (fun i => vector ((q i).localBasis d (c i)).2 (x i))) :
    Word Γ (fun i => vector ((q i).localBasis d (c i)).2
      ((T i).link (g := g i) (j := j i) rfl (x i))) := by
  let l := fun i => (T i).action.act (j i) (g i)
  have hl := f.action.act j hj g hg
  have r := u.source.transport (fun i => (T i).z (j i)) (fun i => (T i).z (l i))
    (f.atRow j hj) (f.atRow l hl) (fun i => (g i).val) hg
    (fun i => ((T i).move (j i) (g i)).symm)
  have y := changeCorner (q := q) (d := d) c _
    (fun i => ((T i).center (l i)).symm) x hx
  exact changeCorner (q := q) (d := d) _ c (fun i => (T i).center (j i)) _
    (r.apply _ y)

theorem reverse (hk : ∀ i, 0 < k i) (g : ∀ i, N i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i).val))
    (x : ∀ i, (Here q A T B i).D)
    (hx : Word Γ (fun i => vector (Here q A T B i).d (x i)))
    (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector ((q i).localBasis d (c i)).2
      (((T i).reverse (B i) (g i) (x i).2 (j i)).val)) := by
  let l := fun i => (T i).action.act (j i) (g i)
  have hl := f.action.act j hj g hg
  exact u.transport f g hg j hj (fun i => ((x i).2 (l i)).val)
    ((u.coordinates f hk).get x hx l hl)

theorem motion (hk : ∀ i, 0 < k i) (g : ∀ i, N i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i).val))
    (x : ∀ i, (Here q A T B i).D)
    (hx : Word Γ (fun i => vector (Here q A T B i).d (x i))) :
    Word Γ (fun i => vector (Here q A T B i).d
      ((x i).1, (T i).reverse (B i) (g i)⁻¹ (x i).2)) := by
  have r := u.coordinates f hk
  refine r.pack (fun i => ((x i).1, (T i).reverse (B i) (g i)⁻¹ (x i).2)) (r.head x hx) ?_
  have v : Scan.Table Γ (fun i => (q i).u ((g i)⁻¹).val) :=
    Word.congr (hg.inv u.source.known.degree) fun i => by simp only [Subgroup.coe_inv, map_inv]
  exact (u.liftFin k).reverse (f.weaken ⟨some, fun _ _ => rfl⟩)
    (fun i => hk i.1) (fun i => (g i.1)⁻¹) (Word.liftFin v k)
    (fun i => x i.1) (hx.liftFin k) Sigma.snd (Num.finIndex Γ k)

theorem act (hk : ∀ i, 0 < k i)
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion (c i))
    (g : ∀ i, N i) (hg : Scan.Table Γ (fun i => (q i).u (g i).val))
    (x : ∀ i, (Here q A T B i).D)
    (hx : Word Γ (fun i => vector (Here q A T B i).d (x i))) :
    Word Γ (fun i => vector (Here q A T B i).d
      ((((T i).turn (B i) (fix i)).act (g i)).restrictScalars (ZMod (p i)) (x i))) :=
  u.motion f hk g hg x hx

theorem turnMap (hk : ∀ i, 0 < k i)
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion (c i))
    (g : ∀ i, N i) (hg : Scan.Table Γ (fun i => (q i).u (g i).val)) :
    Map Γ (fun i => (Here q A T B i).d) (fun i => (Here q A T B i).d)
      (fun i => (((T i).turn (B i) (fix i)).act (g i)).restrictScalars (ZMod (p i))) := by
  refine (u.coordinates f hk).linear
    (fun i => (((T i).turn (B i) (fix i)).act (g i)).restrictScalars (ZMod (p i))) ?_
  intro β Δ e t x hx
  exact (u.weaken t).act (f.weaken t) (fun z => hk (e z)) (fun z => fix (e z))
    (fun z => g (e z)) (Word.weaken hg t) x hx

theorem turnList (hk : ∀ i, 0 < k i)
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion (c i))
    (l : ∀ i, List (N i)) (hg : PermList Γ (fun i => (l i).map ((q i).u.comp (N i).subtype))) :
    Word Γ (fun i => matrix (rowEndBasis (Here q A T B i).d)
      ((l i).map fun g => MulOpposite.op
        ((((T i).turn (B i) (fix i)).act g).restrictScalars (ZMod (p i))))) := by
  let n := fun i => (l i).length
  let π := fun i (g : N i) => (q i).u g.val
  have hn := Atom.Probe.count (l := l) (f := π) hg
  have w := Atom.Probe.entries (l := l) (f := π) hg u.source.known.degree
  have F := f.weaken (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some, fun _ _ => rfl⟩
  have h := (u.liftFin n).turnMap F
    (fun z => hk z.1) (fun z => fix z.1) (fun z => (l z.1).get z.2) w
  let t := fun i g => MulOpposite.op
    ((((T i).turn (B i) (fix i)).act g).restrictScalars (ZMod (p i)))
  exact imageList (V := fun i => (Here q A T B i).D)
    (b := fun i => (Here q A T B i).d) l t hn h

end Display

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
