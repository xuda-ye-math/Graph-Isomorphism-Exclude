module

public import GIReduce.Table.Primitive.Service

@[expose] public section

/-!
# Working in a stabilizer with an unchanged request base

H is the group acting on the current primitive block. Its embedding into
the original G has a computable inverse on its image. Queries still use G.
Generators are compressed on the original numbered permutation domain.
-/

namespace GI.Tables.Fixed

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    (R : Numbered d s G) (r : Rates) (t : Tables.Input G)

abbrev Cmd (α : Type) := Query (fun q : r.Request R t => q.val.Reply) α
abbrev Replies := ∀ q : r.Request R t, q.val.Reply

section
variable {R r t} {α β : Type} (f : Replies R r t)

def Valid (p : Cmd R r t α) := ∀ q ∈ p.requests f, q.val.Good s (f q)

theorem valid_bind (p : Cmd R r t α) (k : α → Cmd R r t β) :
    Valid f (p.bind k) ↔ Valid f p ∧ Valid f (k (p.run f)) := by
  rw [Valid, Query.requests_bind, List.forall_mem_append]
  rfl

theorem valid_done (p : Cmd R r t α) (k : α → β) :
    Valid f (p.bind fun z => .done (k z)) ↔ Valid f p := by
  rw [Valid, Query.requests_bind, Query.requests, List.append_nil]
  rfl

end

structure Scope (R : Numbered d s G) (H : Type) [Group H] where
  embed : H →* G
  back : G → H
  inverse : Function.LeftInverse back embed
  gens : List H
  generated : listGroup gens = ⊤

namespace Scope

variable {R} (S : Scope R H)

def raw : Numbered d s H where
  action := R.action.comp S.embed
  injective := R.injective.comp S.inverse.injective
  gens := S.gens
  generated := S.generated
  classBound := GammaHat.of_injective S.embed S.inverse.injective R.classBound

def base : Numbered d s H where
  action := S.raw.action
  injective := S.raw.injective
  gens := Fibers.compress S.raw S.gens
  generated := (Fibers.compress_exact _ _).trans S.generated
  classBound := S.raw.classBound

theorem length : S.base.gens.length ≤ s ^ 2 := Fibers.compress_length _ _

def send (a : Answer H) : Answer G := a.map (GeneratorCoset.project S.embed)

def read (a : Answer G) : Answer H := a.map (GeneratorCoset.lift S.back [])

theorem send_exact (a : Answer H) :
    (GeneratorCoset.interpret (S.send a)).solutions =
      S.embed '' (GeneratorCoset.interpret a).solutions := projected_solutions S.embed a

theorem read_exact {a : Answer G} (h : (GeneratorCoset.interpret a).solutions ⊆ Set.range S.embed) :
    (GeneratorCoset.interpret (S.read a)).solutions =
      S.embed ⁻¹' (GeneratorCoset.interpret a).solutions := by
  cases a with
  | none => rfl
  | some z =>
    apply GeneratorCoset.lift_correct _ _ _ z _ _ h
    · rw [S.embed.ker_eq_bot S.inverse.injective]
      simp [listGroup]
    · rintro _ ⟨x, rfl⟩
      rw [S.inverse x]

theorem read_image {a : Answer G} {V : Set H} (h : Exact a (S.embed '' V)) :
    Exact (S.read a) V := by
  rw [Exact] at h
  rw [Exact, S.read_exact (h.le.trans (Set.image_subset_range _ _)), h,
    Set.preimage_image_eq _ S.inverse.injective]

theorem send_compact {a : Answer H} (h : Compact s a) : Compact s (S.send a) := by
  intro z he
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
  simpa only [GeneratorCoset.project, List.length_map] using h _ hy

theorem read_compact {a : Answer G} (h : Compact s a) : Compact s (S.read a) := by
  intro z he
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
  simpa only [GeneratorCoset.length_lift, List.length_nil, Nat.add_zero] using h _ hy

variable (R) {m : ℕ} (σ : RightAction G (Fin m)) (a : Fin m)

def stabilizer : Scope R (σ.stabilizer a) where
  embed := (σ.stabilizer a).subtype
  back g := if h : σ.act a g = a then ⟨g, h⟩ else 1
  inverse z := dite_eq_left (show σ.act a z.val = a from z.property)
  gens := Layer.stabilizerList R σ a
  generated := Layer.stabilizerList_exact _ _

end Scope

end GI.Tables.Fixed
