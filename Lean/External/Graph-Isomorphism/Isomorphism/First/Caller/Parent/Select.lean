module

public import Isomorphism.First.Caller.Parent.Exact
public import Isomorphism.First.Caller.Layer.Prepare
public import GIMachine.First.Parent.Keep
public import GIMachine.First.Parent.Rows

@[expose] public section

/-!
# Selecting the next layer and preserving the lower table

The hierarchy selector receives just the row action. Its answer
becomes the prefix required by the upper-column program.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful GI.RAM.First.Parent

variable {G : Type} [Group G] {d n s : ℕ}
    (R : Numbered d s G) (ρ : RightAction G (Fin n)) (c : Cells G n)

theorem rows_eq : rows (packet R ρ c) = rowInput ρ R.gens := by
  have hp (i : Fin R.gens.length) : rowBits (packet R ρ c) i.val =
      (Codec.permutation n).put (ρ.toPerm (R.gens.get i)) := by
    apply First.Meet.writeRow_eq
    exact fun j => congrArg (· + 1) (read_second (ρ := ρ) R c i j)
  change Codec.nat.put n ++ (Codec.nat.put (columns R ρ).length ++
    (List.range (columns R ρ).length).flatMap (rowBits (packet R ρ c))) =
    Codec.nat.put n ++ (Codec.nat.put (R.gens.map ρ.toPerm).length ++
      (R.gens.map ρ.toPerm).flatMap (Codec.permutation n).put)
  rw [columns,List.length_map,List.length_map,List.flatMap_map,
    First.Meet.produce_list _ R.gens ((Codec.permutation n).put ∘ ρ.toPerm) hp]
  rfl

namespace Choice

variable (L : Choice) (P : Projection) (k : ℕ)

def select := First.Parent.preserve k
  (.seq (P.program (30+k+30)) (L.program (30+k+30)))

def cost (N g a b : ℕ) :=
  1 + P.A * (a+1)^P.b + L.A (30+k+30) * (16+N+g)^L.b + 13*a + 10*b + 8

theorem select_run (hn : 2 ≤ n) (u : State) (hl : First.low u) (hh : First.high k u) :
    let p := Least.layer ρ R.gens R.generated hn
    RunsTo (L.select P k) (u.set 0 (packet R ρ c).encode) (u.set 0 (source R p c))
      (L.cost P k n R.gens.length (packet R ρ c).encode.length (legend p).length) := by
  apply preserve_run _ u hl hh
  intro v hv hv'
  have h := P.run (30+k+30) (packet R ρ c) v hv'
  rw [rows_eq] at h
  exact h.seq (L.run (30+k+30) ρ R.gens R.generated hn v hv hv')

end Choice

end GI.Graph.FirstPlans.Frame.Layers
