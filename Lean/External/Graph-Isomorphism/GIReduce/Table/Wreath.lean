module

public import GIReduce.Bound.Intersection.Quotient

@[expose] public section

/-!
# T2. A short wreath request on a faithful base

The caller supplies the two genuine cosets of the lifted question. The
base may already include a single auxiliary permutation group. Only its
numbered permutation action and the two lists are used to prepare the
faithful intersection. The packet includes the whole base generator list.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

structure WreathRequest (d : ℕ) (G : Type) [Group G] where
  q : ℕ
  positive : 1 ≤ q
  short : q ≤ d
  left : GeneratorCoset (Wreath G (Fin q))
  right : GeneratorCoset (Wreath G (Fin q))

namespace WreathRequest

variable (w : WreathRequest d G)

abbrev Source := Wreath G (Fin w.q)
abbrev Reply := Option (GeneratorCoset w.Source)

def row (a : w.Source) : Row s w.q := (R.action ∘ a.base, a.outer)

theorem row_injective : Function.Injective (w.row R) := by
  intro a b h
  exact Wreath.ext (funext fun i => R.injective (congrFun (congrArg Prod.fst h) i))
    (congrArg Prod.snd h)

def rows (a : GeneratorCoset w.Source) : Rows s w.q :=
  (a.generators.map (w.row R), w.row R a.rep)

def packet : Packet where
  degree := s
  blocks := w.q
  groups := (R.gens.map R.action, [], [])
  cosets := (w.rows R w.left, w.rows R w.right)

def measure : ℕ := 16 + (w.packet R).encode.length

theorem min_measure : 16 ≤ w.measure R := Nat.le_add_right _ _

theorem header : s + w.q + 2 ≤ w.measure R :=
  le_trans (w.packet R).header (Nat.le_add_left _ _)

theorem gens_le : R.gens.length ≤ w.measure R := by
  apply le_trans _ (Nat.le_add_left _ _)
  simpa only [packet, List.length_map] using (w.packet R).generators_le

theorem lists_le : w.left.generators.length + w.right.generators.length ≤ w.measure R := by
  apply le_trans _ (Nat.le_add_left _ _)
  simpa only [packet, rows, List.length_map] using (w.packet R).lists

def group : Numbered d (w.q + w.q * s) w.Source where
  action := Wreath.numbered w.q R.action
  injective := Wreath.numbered_injective _ _ R.injective
  gens := Wreath.generators w.q R.gens
  generated := Wreath.generators_spec _ R.generated
  classBound := Wreath.gammaHat R.classBound (by simpa using w.short)

theorem ambient_le : (w.group R).gens.length ≤ w.measure R ^ 3 := by
  have ht := w.header R
  have hn := w.min_measure R
  have hg := w.gens_le R
  have hm := Nat.mul_le_mul_left (w.measure R) hn
  rw [group, Wreath.generators_length, Nat.pow_succ' (n := 2), Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

def input : Input d := (w.group R).request w.left w.right

theorem degree_le : (w.input R).degree + 2 ≤ w.measure R ^ 2 := by
  have ht := w.header R
  have hg := Nat.mul_le_mul (show w.q + 1 ≤ w.measure R by omega)
    (show s + 2 ≤ w.measure R by omega)
  change w.q + w.q * s + 2 ≤ _
  rw [Nat.succ_mul, Nat.mul_add] at hg
  rw [Nat.pow_two]
  omega

theorem input_length : (w.input R).measure ≤ w.measure R ^ 10 := by
  apply le_trans ((w.input R).compressed_size (w.input R).compact)
  rw [show 10 = 2 * 5 from rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left (w.degree_le R) _

def Good (a : w.Reply) : Prop :=
  (GeneratorCoset.interpret a).solutions = w.left.solutions ∩ w.right.solutions ∧
    ∀ b, a = some b → b.generators.length ≤ (w.q + w.q * s) ^ 2

def recover (a : (w.input R).Reply) : w.Reply := (w.group R).recover a

theorem recover_good (a : (w.input R).Reply) (ha : (w.input R).Good a) :
    w.Good (s := s) (w.recover R a) := by
  refine ⟨(w.group R).recover_exact _ _ a ha, ?_⟩
  cases a with
  | none => exact fun _ h => by contradiction
  | some b =>
    intro c hc
    cases Option.some.inj hc
    simp only [GeneratorCoset.project, List.length_map]
    exact ha.2 b rfl

theorem output_length {a : w.Reply} (ha : w.Good (s := s) a)
    (b : GeneratorCoset w.Source) (h : a = some b) :
    b.generators.length ≤ w.measure R ^ 4 := by
  apply le_trans (ha.2 b h)
  rw [show 4 = 2 * 2 from rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ _) (w.degree_le R)) _

end WreathRequest

end GI.Tables
