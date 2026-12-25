module

public import Isomorphism.First.Caller.Listed.Link

@[expose] public section

/-!
# Exact execution of the listed branch

Every occurrence of a lift yields its own conjunction. The last child
of that conjunction is processed first, while different lifts retain
their original order. The result stream is merged only after the last
trial. The proof imposes no transitivity or coverage condition.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k : ℕ} {r : Rates} (P : Packer) (S : Seed) (B : Orbits.Meet (deg+20) k r) (M : Merger)

def assemble : ListedBlock deg k r where
  code := program P S B M
  A := coefficient P S B M
  b := exponent P S B M
  run := by
    intro d hd w h hf f hv n m ρ σ p a c u l hn hc R D s hs hb hw
    let select := p.selected a c u
    let visit := fun z => call hd w h hf r (select z)
    let zs := answers f visit l
    let raw := alignedRaw R p a c u
    let N := Orbits.cost w h hf f D + l.length + raw.length
    have hD : Orbits.cost w h hf f (Tables.Listed.alternatives visit l) ≤ N :=
      le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have ht := (Orbits.base_le f D).trans hD
    have hl := Orbits.bits_lower (w := w) (h := h) (hf := hf)
    have hm : l.length ≤ N := by unfold N; omega
    have hsizes (i) (_ : i ∈ l) : (select i).length ≤ N :=
      (p.selected_length a c u i).trans (by omega)
    have hz : ∀ z ∈ zs, Compact w.p z := by
      intro z hmem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
      exact Tables.Listed.conjunction_compact _ _ _ _ _ _
    let t := s.set 0 []
    have he : (localPort (deg+12)).prepared d t := by
      refine ⟨fun i hi => ?_,hs.2⟩
      exact (State.set_other _ (by omega : i ≠ 0) _).trans (hs.1 i hi)
    have tb : t.reg (30+deg) = Orbits.bits w h hf :=
      (State.set_other _ (by omega) _).trans hb
    have start := closed_run he P.program (P.run _ R p a c u l)
    have main := core_run S B he (State.set_here ..) hd f hv select l tb
      (fun i _ => p.selected_compact a c u hc i) hm hsizes hD
    have finish := closed_run he M.program (M.run _ R zs hz)
    have full := LocalRun.after start (main.before finish)
    have eq : t.set 0 (First.Listed.source R p a c u l) = s := by
      rw [show t = _ from rfl,State.set_set]
      exact s.set_eq hw
    have len : zs.length = l.length := List.length_map _
    have out : merged R zs = Orbits.wire w h hf (D.run f) := finish_eq f visit l
    rw [eq,out,show t = _ from rfl,State.set_set,len] at full
    exact full.mono (price P S B M (by omega : w.p ≤ N) hm
      (show raw.length ≤ N by unfold N; omega) (by omega))

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
