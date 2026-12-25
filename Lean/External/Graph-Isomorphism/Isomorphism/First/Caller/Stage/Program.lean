module

public import Isomorphism.First.Caller.Stage.Cells

@[expose] public section

/-!
# From a cell resolver to a full hierarchy stage

The dialogue includes the local work and request volume of every
ordered pair. This common bound and the original packet size control
preparation, the two sweeps, and restoration of the caller's registers.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Stage GI.Tables

variable {deg k a : ℕ} {r : Rates} {M : Orbits.Services r a}

theorem stage_realized (C : Cell deg k M) :
    ∃ S : Stage deg k M, S.code = First.Stage.program deg First.Stage.extract C.code := by
  obtain ⟨A,b,price⟩ := budget_bound First.Stage.extract C.A C.b
  refine ⟨⟨First.Stage.program deg First.Stage.extract C.code,A,b,?_⟩,rfl⟩
  intro d hd w h hf f hv n m ρ σ p c hn hp hm ht hc small R D s hs h₀
  let N := cost w h hf f D
  let u := context R p c
  let head := header R σ ++ Codec.nat.put m
  let data := fun i j => Orbits.wire w h hf (D.run f i j)
  have base : (Orbits.bits w h hf).length+2 ≤ N := by unfold N cost; omega
  have width : (Orbits.bits w h hf).length+16 ≤ N+16 := by omega
  have hctx : u.length + 16 ≤ (N+16)^16 := context_length w h hf p c hn small width
  have valid : SmallCells w.p (D.run f) := Layer.advance_compact _ _ _ _ _ _ _ _ _
  have hpacket := packet_length w h hf (D.run f) σ (hm.le.trans hn) valid width
  have encode : head ++ gridBits data = (packet R σ (D.run f)).encode :=
    Traversal.packet_eq R σ (D.run f)
  have out : (head ++ gridBits data).length ≤ (N+16)^14 := by
    rw [encode]
    exact (Nat.le_add_right _ _).trans hpacket
  have hhead : head.length ≤ (N+16)^14 := by
    rw [List.length_append] at out
    exact (Nat.le_add_right _ _).trans out
  have bound : m ≤ N+16 := hm.le.trans (hn.trans
    ((Nat.le_add_right _ 1).trans (dimension_bounds w h hf width).2.2.1))
  have cell := Traversal.solver hd w h hf f p c hn hp C hv hm ht hc small
  have block := program_run First.Stage.extract (columns R σ) (source R p c) s cell
    (fun j hj => hs.1.1 j (.inr hj)) (Traversal.initial w h hf hs) h₀
  have run := block.mono ((work_le First.Stage.extract C.A C.b
    ((Nat.le_add_right _ _).trans hctx) hhead bound out).trans (price N (by omega)))
  change First.Sweep.LocalRun _ _ _ (s.set 0 (head ++ gridBits data))
    (gridLog (fun i j => (Traversal.visit hd w h hf p c hn hp M (i,j)).requests f)) _ at run
  rw [encode, Traversal.requests] at run
  exact run

noncomputable def stage (C : Cell deg k M) : Stage deg k M := (stage_realized C).choose

theorem stage_exists (C : Cell deg k M) : Nonempty (Stage deg k M) := ⟨stage C⟩

theorem stage_program (C : Cell deg k M) :
    (stage C).code = First.Stage.program deg First.Stage.extract C.code :=
  (stage_realized C).choose_spec

end GI.Graph.FirstPlans.Frame.Layers
