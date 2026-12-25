module

public import GIReduce.Bound.Height.Rows.Alphabet

@[expose] public section

/-!
# An intrinsic description of the symbols

Membership is tested against any natural model, so transporting
the list along a group isomorphism preserves its set of entries.
The order of the list need not be preserved.
-/

namespace GI.Faithful.Rows.Alphabet

open GI.Height GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

variable {T U : Type} [Group T] [Group U]

def symbol (p : Finset T) : Prop :=
  (letters T < 9 → ∃ t, p = {t}) ∧ ∀ v, 9 ≤ v → ∀ e : T ≃* Alt v,
    ∃ x, ∀ t, t ∈ p ↔ (e t).val.IsThreeCycle ∧ x ∈ (e t).val.support

theorem symbol_map (e : T ≃* U) {p : Finset T} (hp : symbol p) :
    symbol (p.map e.toEquiv.toEmbedding) := by
  constructor
  · intro hs
    obtain ⟨t,rfl⟩ := hp.1 ((letters_congr e).trans_lt hs)
    exact ⟨e t,Finset.map_singleton _ _⟩
  intro v hv f
  obtain ⟨x,hx⟩ := hp.2 v hv (e.trans f)
  refine ⟨x,fun t => ?_⟩
  obtain ⟨u,rfl⟩ := e.surjective t
  exact (Finset.mem_map' e.toEquiv.toEmbedding).trans (hx u)

variable [DecidableEq T] [DecidableEq U] (a : Alphabet T) (b : Alphabet U)

omit [DecidableEq U] in
theorem member (p : Finset T) : p ∈ a.points ↔ symbol p := by
  constructor
  · intro hp
    refine ⟨fun h => (a.small h p).mp hp,?_⟩
    intro v hv e
    obtain ⟨z,hm,he⟩ := a.large v hv e
    rw [he] at hp
    obtain ⟨x,rfl⟩ := (hm.represented p).mp hp
    refine ⟨x,fun t => ?_⟩
    rw [Sample.profile,Finset.mem_filter,List.mem_toFinset,hm.member]
    rfl
  intro hp
  by_cases hv : letters T < 9
  · exact (a.small hv p).mpr (hp.1 hv)
  obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters T)).2
  obtain ⟨z,hm,he⟩ := a.large _ (by omega) e
  obtain ⟨x,hx⟩ := hp.2 _ (by omega) e
  rw [he]
  refine (hm.represented p).mpr ⟨x,Finset.ext fun t => ?_⟩
  rw [Sample.profile,Finset.mem_filter,List.mem_toFinset,hm.member,hx]
  rfl

theorem moved (e : T ≃* U) {p : Finset T} (hp : p ∈ a.points) :
    p.map e.toEquiv.toEmbedding ∈ b.points :=
  (b.member _).mpr (symbol_map e ((a.member _).mp hp))

abbrev Index := Fin a.points.length

def lookup (p : Finset T) (hp : p ∈ a.points) : a.Index :=
  ⟨_,List.idxOf_lt_length_of_mem hp⟩

theorem at_lookup (p : Finset T) (hp : p ∈ a.points) :
    a.points.get (a.lookup p hp) = p := List.idxOf_get _

def transport (e : T ≃* U) (i : a.Index) : b.Index :=
  b.lookup _ (a.moved b e (a.points.get_mem i))

theorem transported (e : T ≃* U) (i : a.Index) :
    b.points.get (a.transport b e i) = (a.points.get i).map e.toEquiv.toEmbedding :=
  b.at_lookup _ _

end GI.Faithful.Rows.Alphabet

