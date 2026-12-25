module

public import GITheory.Abelian.Types.Patches
public import GITheory.Bound.Intersection.ComputedLifts

@[expose] public section

/-!
# Selecting lifts and recovering local kernels

The source and the top are represented by faithful permutation actions.
Paired sifting on an entry recovers both one representative with prescribed
top and generators for the trivial-top part of its source subgroup.
-/

namespace GI.Abelian.Types.Projection

open GI.Faithful

variable {G Q : Type*} [Group G] [Group Q] {H : Subgroup G} (p : Projection H Q)

structure Recovery (p : Projection H Q) where
  run : ∀ s, Lifts p.π (listGroup s)
  extra : ℕ
  bound : ∀ s, (run s).kernel.length ≤ s.length + extra

def recover {m n : ℕ} (u : G →* Equiv.Perm (Fin m)) (v : Q →* Equiv.Perm (Fin n))
    (hu : Function.Injective u) (hv : Function.Injective v) : p.Recovery where
  run := Lifts.compute u v hu hv p.π
  extra := (n+m)*(m+n)
  bound := Lifts.kernelList_length u v hu p.π

namespace Recovery

variable {p} (L : p.Recovery)

def pick (e : Option (GeneratorCoset G)) (q : Q) : G :=
  match e with
  | none => 1
  | some u => (L.run u.generators).representative u.rep q

theorem pick_spec {e : Option (GeneratorCoset G)} {q : Q}
    (hq : q ∈ p.π '' (GeneratorCoset.interpret e).solutions) :
    L.pick e q ∈ (GeneratorCoset.interpret e).solutions ∧ p.π (L.pick e q) = q := by
  cases e with
  | none =>
    obtain ⟨_,hg,_⟩ := hq
    contradiction
  | some u =>
    change q ∈ p.π '' RightSet (listGroup u.generators) u.rep at hq
    rw [project_coset] at hq
    exact ⟨(L.run _).representative_mem hq,(L.run _).representative_maps hq⟩

/-- Require common top even on malformed replies. -/
def select (e : Option (GeneratorCoset G)) (q : Q) : G :=
  let g := L.pick e q
  g * (p.lift (p.π g))⁻¹ * p.lift q

theorem selected_top (e : Option (GeneratorCoset G)) (q : Q) : p.π (L.select e q) = q := by
  unfold select
  dsimp only
  rw [map_mul,map_mul,map_inv,p.right_inv,p.right_inv,mul_inv_cancel,one_mul]

theorem selected {e : Option (GeneratorCoset G)} {q : Q}
    (hq : q ∈ p.π '' (GeneratorCoset.interpret e).solutions) :
    L.select e q ∈ (GeneratorCoset.interpret e).solutions := by
  obtain ⟨hg,he⟩ := L.pick_spec hq
  simpa only [select,he,inv_mul_cancel_right] using
    (show L.pick e q ∈ (GeneratorCoset.interpret e).solutions from hg)

def restricted (s : List G) : List H :=
  (L.run s).kernel.attach.map fun g => ⟨g.val,by
    have hg : g.val ∈ listGroup (L.run s).kernel := Subgroup.subset_closure g.property
    rw [(L.run s).kernel_eq,p.kernel] at hg
    exact hg.2⟩

theorem restricted_length (s : List G) : (L.restricted s).length ≤ s.length + L.extra := by
  rw [restricted,List.length_map,List.length_attach]
  exact L.bound s

theorem restricted_map (s : List G) :
    (listGroup (L.restricted s)).map H.subtype = listGroup s ⊓ H := by
  have he : (L.restricted s).map H.subtype = (L.run s).kernel := by
    rw [restricted,List.map_map]
    exact (List.attach_map_val (l := (L.run s).kernel) (f := id)).trans (List.map_id _)
  rw [← listGroup_map,he,(L.run s).kernel_eq,p.kernel]

theorem restricted_iff (s : List G) (g : H) :
    g ∈ listGroup (L.restricted s) ↔ g.val ∈ listGroup s := by
  have h := L.restricted_map s
  constructor
  · intro hg
    exact (h.le ⟨g,hg,rfl⟩).1
  · intro hg
    obtain ⟨g',hg',he⟩ := h.ge ⟨hg,g.property⟩
    exact H.subtype_injective he ▸ hg'

end Recovery

end GI.Abelian.Types.Projection
