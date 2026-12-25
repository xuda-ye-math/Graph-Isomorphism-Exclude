module

public import Isomorphism.First.Caller.Dispatch.Interface

@[expose] public section

/-!
# Querying the actual permutation image of one block

The image solver receives a restricted permutation homomorphism of the
stabilizer. Each successful lift retains both coordinates in exactly
the order used by the subsequent conjunctions. Overflow preserves
the aligned word for the primitive service.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.RAM.First.Cap

variable {deg a d n m : ℕ}
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (i : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)

def host : Host :=
  ⟨d,Orbits.bits w h hf,w.p,(p.children i).points.length,
    First.Blocks.raw (w.firstBase h hf) p i c u⟩

def scanned (a : ℕ) :=
  let R := w.firstBase h hf
  match p.scan R i (w.firstTable h hf) a with
  | none => false :: alignedRaw R p i c u
  | some l => true :: listedInput R p i c u l

theorem host_ready (s : State) (hr : ready deg w h hf s)
    (hw : s.reg 0 = alignedRaw (w.firstBase h hf) p i c u) :
    (host w h hf p i c u).ready deg s :=
  ⟨hw,hr.1.2,hr.2,hr.1.1 1 (.inl (by decide)),fun j hj => hr.1.1 j (.inr hj)⟩

theorem host_width :
    (host w h hf p i c u).width =
      (alignedRaw (w.firstBase h hf) p i c u).length+d+(Orbits.bits w h hf).length+1 := rfl

theorem host_limit (a : ℕ) :
    (host w h hf p i c u).data.limit a = limit (w.firstBase h hf) (w.firstTable h hf) a := rfl

theorem scan_run (S : First.Scan.Routine) (a : ℕ) (s : State) (hr : ready deg w h hf s)
    (hw : s.reg 0 = alignedRaw (w.firstBase h hf) p i c u) {N : ℕ}
    (hN : (host w h hf p i c u).width+18+
      limit (w.firstBase h hf) (w.firstTable h hf) a ≤ N) :
    RunsTo (Host.route S a deg) s (s.set 0 (scanned w h hf p i c u a))
      (Host.ratio S a deg * N^Host.powerBound S a deg) := by
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  let y := host w h hf p i c u
  let v := R.action.comp (σ.stabilizer i).subtype
  let gs := Layer.stabilizerList R σ i
  let z := First.Scan.output (p.children i).action v gs (limit R t a)
  have he : (y.raw.stabilizers).length = gs.length := List.length_map _
  have run := y.route_run S a deg s (host_ready w h hf p i c u s hr hw)
    (hr.1.1 2 (.inl (by decide))) z (by
      intro q hl hh
      rw [he]
      exact S.run _ (p.children i).action v gs (limit R t a) q hl hh) hN
  have eq : z ++ y.raw.encode = scanned w h hf p i c u a := by
    change First.Scan.output _ _ _ _ ++ _ = _
    unfold First.Scan.output
    dsimp only [scanned]
    change ((Packet.columnCodec w.p _).list.option.put
      ((p.scan R i t a).map (fun xs => xs.map (v.prod (p.children i).action.toPerm)))) ++
      y.raw.encode = _
    cases hs : p.scan R i t a <;> rfl
  rw [eq] at run
  exact run

end GI.Graph.FirstPlans.Frame.Layers
