module

public import GIReduce.Table.Fixed.Prefix.Tree

@[expose] public section

/-!
# A fixed series with a separate solver above its last group

The upper solver works on the original ambient group. Its guard says
only that the specified normal subgroup acts trivially on its rows.
All table cells throughout the refined interval retain their original
ambient group and the action on the original domain is never discarded.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d k : ℕ}
    {x : ImageTask d k} {R : Numbered d s G} {r : Rates}
    (D : Projection d s x.b H x.P) (S : Scope R H) (t : Tables.Input G)
    (hd : 1 ≤ d) (M : Merge r d)

abbrev At (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (B : Node x) :=
  Solver R r t (B.group.comap D.project)

def run : {B U : Node x} → Prefix B U → At D R r t U → At D R r t B
  | B, U, .one h, next => fun ρ hb c =>
    (D.factor (B.factor U h)).stage S t hd M next ρ hb c
  | _, _, .join low high, next => run low (run high next)

variable {B U : Node x} (T : Prefix B U) (next : At D R r t U) (f : Replies R r t)

theorem sound (hm : M.Correct) (hs : Sound t f next) :
    Sound t f (T.run D S t hd M next) := by
  induction T with
  | @one B U h => exact (D.factor (B.factor U h)).stage_sound S t hd M f _ hm hs
  | join _ _ hl hu => exact hl _ (hu _ hs)

theorem compressed (hs : Compressed t f next) :
    Compressed t f (T.run D S t hd M next) := by
  induction T with
  | one h =>
    intro n ρ hb c
    dsimp only [run]
    rw [Factor.stage, Query.run, Query.run_bind]
    exact hs _ _ _
  | join _ _ hl hu => exact hl _ (hu _ hs)

end GI.Tables.Fixed.Prefix
