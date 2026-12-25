module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Orbit

@[expose] public section

/-!
# The first orbit member and its prescribed transport

Both searches use the same transversal. The anchor is the first
listed position in the reached set. The transport is the inverse
of the first representative carrying the input to that position
under the right action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.OrbitScan

open Formula Image GI.Faithful GI.RAM.Quartic.Spectral GI.Vector.Coordinates
open GI.Vector.Coordinates.Decompose.Effective GI.RAM.First.Affine.Chart LabelScheme
open Atom.Probe

variable {α : Type} {Γ : Context α} {m : α → ℕ}
    {G X : α → Type} [∀ i, Group (G i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {u : ∀ i, G i →* Perm (m i)} {π : ∀ i, G i →* Equiv.Perm (X i)}
    {a : ∀ i, X i} {xs : ∀ i, List (X i)}

private theorem occurs {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (a b : X) (s : List G) :
    (∃ j : Fin (Sift.orbitReps (RightAction.ofPerm π) a s).length,
      (RightAction.ofPerm π).act a ((Sift.orbitReps (RightAction.ofPerm π) a s).get j) = b) ↔
      b ∈ SlotOrbit.orbit π s a := by
  rw [SlotOrbit.orbit,Sift.mem_reached]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,List.get_mem _ j,hj⟩
  rintro ⟨g,hg,h⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
  exact ⟨j,h⟩

private theorem successful {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (a : X) (s : List G) (xs : List X) (hxs : Listing xs) :
    (Sift.orbitReps (RightAction.ofPerm π) a s).find? (fun g =>
      decide ((RightAction.ofPerm π).act a g = SlotOrbit.first π s xs a)) =
      some (SlotOrbit.route π s xs a)⁻¹ := by
  have ht := List.find?_some (SlotOrbit.first_some π s xs hxs.full a)
  obtain ⟨g,hg,he⟩ := (Sift.mem_reached _ _ _).mp (show SlotOrbit.first π s xs a ∈
    SlotOrbit.orbit π s a from of_decide_eq_true ht)
  rw [SlotOrbit.route,inv_inv]
  cases eq : (Sift.orbitReps (RightAction.ofPerm π) a s).find? fun g =>
      decide ((RightAction.ofPerm π).act a g = SlotOrbit.first π s xs a) with
  | none => exact (List.find?_eq_none.mp eq g hg (decide_eq_true he)).elim
  | some _ => rfl

variable (h : Moves Γ u π xs a) (ord : ∀ i, Listing (xs i))
    (hm : Num Γ m) (hn : Num Γ (fun i => (xs i).length))
    (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (u i)))

include h ord hm hn hs

theorem contains (b : ∀ i, X i) (hb : At Γ xs b) :
    Num Γ (fun i => bit (b i ∈ SlotOrbit.orbit (π i) (s i) (a i))) := by
  let ρ := fun i => RightAction.ofPerm (π i)
  let l := fun i => Sift.orbitReps (ρ i) (a i) (s i)
  let n := fun i => (l i).length
  have hr := (transversal h ord hm hn s hs).1
  have hlen := count (l := l) (f := fun i => u i) hr
  have hr' := Atom.Probe.entries (l := l) (f := fun i => u i) hr hm
  have hv := h (Δ := Γ.bindFin n) Sigma.fst ⟨some,fun _ _ => rfl⟩
    (fun z => (l z.1).get z.2) hr'
  apply (bit_exists (q := fun i j => (ρ i).act (a i) ((l i).get j) = b i) hlen
    (same (fun z => ord z.1) hv (hb.liftFin n))).congr
  exact fun i => congrArg bit (propext (occurs (π i) (a i) (b i) (s i)))

theorem anchor : At Γ xs (fun i => SlotOrbit.first (π i) (s i) (xs i) (a i)) := by
  let n := fun i => (xs i).length
  have hw : Moves (Γ.bindFin n) (fun z => u z.1) (fun z => π z.1)
      (fun z => xs z.1) (fun z => a z.1) := by
    intro β Δ e inc
    exact h (fun z => (e z).1) ⟨fun k => inc.port (some k),fun k z => inc.value (some k) z⟩
  have ht := contains (π := fun z => π z.1) (a := fun z => a z.1) (u := fun z => u z.1)
    (Γ := Γ.bindFin n) (fun {β} {Δ} => hw (β := β) (Δ := Δ)) (fun z => ord z.1) (hm.liftFin n) (hn.liftFin n)
    (fun z => s z.1) (hs.liftFin n) (fun z => (xs z.1).get z.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  refine find_some (l := xs) (q := fun i b => decide (b ∈ SlotOrbit.orbit (π i) (s i) (a i)))
    hn ?_ (fun i => SlotOrbit.first_some (π i) (s i) (xs i) (ord i).full (a i))
  exact ht.congr fun _ => by rw [decide_eq_true_eq]

theorem transport :
    Scan.Table Γ (fun i => u i (SlotOrbit.route (π i) (s i) (xs i) (a i))) := by
  let ρ := fun i => RightAction.ofPerm (π i)
  let l := fun i => Sift.orbitReps (ρ i) (a i) (s i)
  let n := fun i => (l i).length
  have hr := (transversal h ord hm hn s hs).1
  have hlen := count (l := l) (f := fun i => u i) hr
  have hr' := Atom.Probe.entries (l := l) (f := fun i => u i) hr hm
  have hv := h (Δ := Γ.bindFin n) Sigma.fst ⟨some,fun _ _ => rfl⟩
    (fun z => (l z.1).get z.2) hr'
  have he := same (fun z => ord z.1) hv ((anchor h ord hm hn s hs).liftFin n)
  obtain ⟨j,hj,eq⟩ := find_some (l := l) (q := fun i g =>
    decide ((ρ i).act (a i) g = SlotOrbit.first (π i) (s i) (xs i) (a i))) hlen
      (he.congr fun _ => by rw [decide_eq_true_eq])
      (fun i => successful (π i) (a i) (s i) (xs i) (ord i))
  have ht := Atom.Probe.get (l := l) (f := fun i => u i) hr hm (i := j) hj
  apply Word.congr (ht.inv hm)
  intro i
  simp only [eq,map_inv,inv_inv]

end GI.RAM.First.Quartic.OrbitScan

