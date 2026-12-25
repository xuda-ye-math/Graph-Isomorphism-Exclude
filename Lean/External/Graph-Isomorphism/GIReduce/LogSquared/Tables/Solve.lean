module

public import GIReduce.LogSquared.Tables.Chain
public import GIReduce.LogSquared.Tables.Leaves

@[expose] public section

/-!
# The transitive row solver given a bounded chain

The image table supplies a uniform cutoff for each child enumeration.
It never multiplies the number of recursive requests. Both positive and
negative answers concern the entire original group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {T : Type} [Group T] (D : Listing T) (ν : G →* T) (hf : μ.ker ≤ ν.ker)
    (τ : RightAction T (Fin m)) (i : Fin m) (ht : τ.Transitive)
    {S : Node T} (hs : S.group ≤ τ.stabilizer i)
    (C : Chain B S) (c : Cells G m) (f : Reply I)

omit [Group T] in
include D in
theorem Listing.card : Nat.card T ≤ D.elements.length := by
  have h : Function.Surjective D.elements.get := fun x => List.get_of_mem (D.all x)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective _ h

def solveChain : Solver I (Answer G) :=
  refineRows R hg rels hr (toRows D ν τ i ht S hs) c (build D ν D.card C)
    (hf.trans (S.fixes D ν))

theorem chain_answer (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (hsz : SmallCells s c) :
    let x := solveChain R hg rels hr D ν hf τ i ht hs C c
    Budget B s (S.group.index^3) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches (τ.comap ν) (entries c))) := by
  have h := refined R hg rels hr (toRows D ν τ i ht S hs) c
    (build D ν D.card C) (hf.trans (S.fixes D ν)) f hc hv hsz
  exact ⟨by rw [← S.count D]; exact h.1,h.2⟩

theorem chain_trace {a b : ℕ} (hb : B ≤ (d+2)^b) (hn : S.group.index ≤ (m+2)^a) :
    Budget ((d+2)^b) s ((m+2)^(a*3)) f (solveChain R hg rels hr D ν hf τ i ht hs C c) :=
  short_trace R hg rels hr (toRows D ν τ i ht S hs) c (build D ν D.card C)
    (hf.trans (S.fixes D ν)) f hb ((S.count D).le.trans hn)

end GI.LogSquared.Star
