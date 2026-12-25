module

public import Isomorphism.SingleExponential.Chief.Render.RoutesData
public import Isomorphism.SingleExponential.Chief.Render.Orbit
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Path
public import Isomorphism.SingleExponential.Chief.Render.Equations

@[expose] public section

/-!
# Reading an independent route

On a small slot the chosen word acts at the orbit representative.
The two transporters carry it from the source to the destination.
Large slots keep their position and use the supplied word directly.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential.Parsed

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM.Header

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

omit [∀ i, Nontrivial (z i).M.V] in
private theorem branch {P : α → Prop} (hp : Num Γ (fun i => bit (P i)))
    {a : ∀ i, (z i).C.activeSlots} {n : α → ℕ} {g : ∀ i, Perm (n i)}
    (yes : Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => a i.val) ∧
      Scan.Table (Γ.reindex (@Subtype.val α P)) (fun i => g i.val))
    (no : Active (Γ.reindex (@Subtype.val α (fun i => ¬ P i)))
      (fun i => z i.val) (fun i => a i.val) ∧
      Scan.Table (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => g i.val)) :
    Active Γ z a ∧ Scan.Table Γ g :=
  ⟨Active.make (cases_word hp (Active.key yes.1) (Active.key no.1)),cases_word hp yes.2 no.2⟩

private theorem pullPerms {m : α → ℕ} {xs : ∀ i, List (Perm (m i))}
    (s : PermList Γ xs) (inc : Inclusion Γ Δ e) :
    PermList Δ (fun i => xs (e i)) := Word.weaken s inc

private theorem transportProduct {X : α → Type} [∀ i, Group (X i)] {m : α → ℕ}
    (u : ∀ i, X i →* Perm (m i)) (a b c : ∀ i, X i) (n : Num Γ m)
    (ha : Scan.Table Γ (fun i => u i (a i))) (hb : Scan.Table Γ (fun i => u i (b i)))
    (hc : Scan.Table Γ (fun i => u i (c i))) :
    Scan.Table Γ (fun i => u i ((a i)⁻¹ * b i * c i)) := by
  apply Word.congr (((ha.inv n).mul hb n).mul hc n)
  intro i
  simp only [map_mul,map_inv]

variable (p : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))

include p s in
theorem readTransport (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) :
    Scan.Table Γ (fun i => (z i).u ((((z i).atom (r i)).orbit.transport (a i)).val)) :=
  (p.transports s a ha).2

include p s in
theorem between (a b : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) (hb : Active Γ z (fun i => (b i).val))
    (g : ∀ i, (z i).M.G) (hg : Scan.Table Γ (fun i => (z i).u (g i))) :
    Scan.Table Γ (fun i => (z i).u
      ((((z i).atom (r i)).orbit.transport (b i)).val⁻¹ * g i *
       (((z i).atom (r i)).orbit.transport (a i)).val)) :=
  transportProduct (fun i => (z i).u)
    (fun i => (((z i).atom (r i)).orbit.transport (b i)).val) g
    (fun i => (((z i).atom (r i)).orbit.transport (a i)).val)
    p.shown.data.degree (p.readTransport s b hb) hg (p.readTransport s a ha)

variable (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (h : ∀ i, ((z i).atom (r i)).Routing (w i))
    (hv : VisibleRouting Γ z r w h)

include p s hv

set_option maxHeartbeats 460000 in
theorem routeData : RouteData Γ (fun i => (z i).equations) (fun i => (h i).route) := by
  intro β Δ e inc a ha
  let P := fun i => ((z (e i)).atom (r (e i))).large (a i)
  apply branch (P := P) (p.large inc a ha)
  · let j := @Subtype.val β P
    have incl : Inclusion Δ (Δ.reindex j) j := ⟨id,fun _ _ => rfl⟩
    let b := fun i : Subtype P =>
      (⟨a (j i),i.property⟩ : ((z (e (j i))).atom (r (e (j i)))).Big)
    have t := hv.big (chain inc incl) b (ha.weaken incl)
    refine ⟨Spectral.At.congr (ha.weaken incl) ?_,Word.congr t ?_⟩
    · exact fun i => ((h (e (j i))).big_source (b i)).symm
    · intro i
      exact congrArg (fun g => (Codec.permutation _).put ((z (e (j i))).u g))
        ((h (e (j i))).big_letter (b i)).symm
  · let j := @Subtype.val β (fun i => ¬ P i)
    have incl : Inclusion Δ (Δ.reindex j) j := ⟨id,fun _ _ => rfl⟩
    let b := fun i : {t // ¬ P t} =>
      (⟨a (j i),i.property⟩ : ((z (e (j i))).atom (r (e (j i)))).Small)
    have src := hv.source (chain inc incl) b (ha.weaken incl)
    have q := p.weaken (chain inc incl)
    have sg := pullPerms s (chain inc incl)
    have t := q.between sg b
      (fun i => ((z (e (j i))).atom (r (e (j i)))).source (w (e (j i))) (b i))
      (ha.weaken incl) src (fun i => ((h (e (j i))).small (b i)).val)
      (hv.small (chain inc incl) b (ha.weaken incl))
    refine ⟨Spectral.At.congr src ?_,Word.congr t ?_⟩
    · exact fun i => ((h (e (j i))).small_source (b i)).symm
    · intro i
      exact congrArg (fun g => (Codec.permutation _).put ((z (e (j i))).u g))
        ((h (e (j i))).small_letter (b i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential.Parsed

end
