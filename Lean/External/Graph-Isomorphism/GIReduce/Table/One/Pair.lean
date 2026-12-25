module

public import GIReduce.Table.One.Solve

@[expose] public section

/-!
# A single-block intersection on the original base

Ordinary intersection is the one-block case. Both lists are sent in the
same coordinates and the returned list is projected and recompressed.
Empty operands require no query. The compression bound also holds on
arbitrary reply traces, which lets later charges be independent of validity.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

def Exact (a : Answer G) (U : Set G) :=
  (GeneratorCoset.interpret a).solutions = U

def Compact (s : ℕ) (a : Answer G) :=
  ∀ z, a = some z → z.generators.length ≤ s ^ 2

theorem shrink_compact (a : Answer G) : Compact s (shrink R a) := by
  intro z he
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp he
  exact Fibers.compress_length R _

theorem shrink_exact (a : Answer G) :
    (GeneratorCoset.interpret (shrink R a)).solutions = (GeneratorCoset.interpret a).solutions := by
  cases a with
  | none => rfl
  | some z =>
    change RightSet (listGroup (Fibers.compress R z.generators)) z.rep = _
    rw [Fibers.compress_exact]
    rfl

theorem One.compact (r : Rates) (source t : Tables.Input G) (hd : t.rows ≤ d)
    (f : ∀ q : r.Request R source, q.val.Reply) :
    Compact s ((expand r R source t hd).run f) := by
  unfold expand
  split
  · split
    · exact fun _ h => by contradiction
    · exact shrink_compact R _
  · exact shrink_compact R (some (Tables.Input.whole R))

namespace Pair

def embed (G : Type) [Group G] : G →* Wreath G (Fin 1) where
  toFun g := ⟨fun _ => g, 1⟩
  map_one' := rfl
  map_mul' _ _ := Wreath.ext rfl (one_mul _).symm

def base (G : Type) [Group G] : Wreath G (Fin 1) →* G where
  toFun w := w.base 0
  map_one' := rfl
  map_mul' w z := by
    change w.base 0 * z.base (w.outer⁻¹ 0) = _
    rw [Subsingleton.elim (w.outer⁻¹ 0) 0]

theorem base_embed : Function.LeftInverse (base G) (embed G) := fun _ => rfl

variable (hd : 1 ≤ d) (a b : GeneratorCoset G)

def request : WreathRequest d G :=
  ⟨1, le_rfl, hd, a.project (embed G), b.project (embed G)⟩

def read (z : (request hd a b).overBase.Reply) : Answer G :=
  shrink R (((request hd a b).projectAnswer z).map (GeneratorCoset.project (base G)))

theorem read_exact (z : (request hd a b).overBase.Reply)
    (h : (request hd a b).overBase.Good s z) :
    Exact (read R hd a b z) (a.solutions ∩ b.solutions) := by
  have he : (GeneratorCoset.interpret ((request hd a b).projectAnswer z)).solutions =
      (a.project (embed G)).solutions ∩ (b.project (embed G)).solutions :=
    ((request hd a b).project_good _ h).1
  rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct,
    ← Set.image_inter base_embed.injective] at he
  exact (shrink_exact R _).trans ((projected_solutions (base G) _).trans
    ((congrArg (Set.image (base G)) he).trans (base_embed.image_image _)))

variable (r : Rates) (t : Tables.Input G)

def send : One.Dialogue r R t :=
  let w := request hd a b
  let q : r.Request R t := ⟨w.overBase, w.allowed _ _⟩
  .charge ((q.val.measure R + (1 + s) ^ 2 + 1) * t.measure R ^ r.operation)
    (.ask q fun z => .done (read R hd a b z))

def meet : Answer G → Answer G → One.Dialogue r R t
  | some x, some y => send R hd x y r t
  | _, _ => .charge (t.measure R ^ r.operation) (.done none)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem send_exact (h : ∀ q ∈ (send R hd a b r t).requests f, q.val.Good s (f q)) :
    Exact ((send R hd a b r t).run f) (a.solutions ∩ b.solutions) := by
  let w := request hd a b
  let q : r.Request R t := ⟨w.overBase, w.allowed _ _⟩
  exact read_exact R hd a b _ (h q List.mem_cons_self)

theorem correct (x y : Answer G)
    (h : ∀ q ∈ (meet R hd r t x y).requests f, q.val.Good s (f q)) :
    Exact ((meet R hd r t x y).run f)
      ((GeneratorCoset.interpret x).solutions ∩ (GeneratorCoset.interpret y).solutions) := by
  cases x <;> cases y
  · exact (Set.empty_inter _).symm
  · exact (Set.empty_inter _).symm
  · exact (Set.inter_empty _).symm
  · exact send_exact R hd _ _ r t f h

theorem compact (x y : Answer G) : Compact s ((meet R hd r t x y).run f) := by
  cases x <;> cases y
  · exact fun _ h => by contradiction
  · exact fun _ h => by contradiction
  · exact fun _ h => by contradiction
  · exact shrink_compact R _

end Pair

end GI.Tables
