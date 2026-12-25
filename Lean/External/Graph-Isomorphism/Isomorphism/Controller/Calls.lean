module

public import GIReduce.Graph.Controller.Reply
public import Isomorphism.Protocol

@[expose] public section

/-!
# Calling the stabilizer on numbered data

A single call transforms the actual packet in place. A renumbered
controller observes the decoded reply of its own call. There is no
assumption relating this list to the reply on the original request.
-/

noncomputable section

namespace GI.Graph

open RAM

variable {d : ℕ} {q : Request d} {f : StringSolver d}

theorem Numbering.call (e : Numbering q) (ctx : Interface) (s : State)
    (ready : ctx.prepared d s) (wire : s.reg ctx.slot = e.payload.encode) :
    Block.Eval (ctx.port f) .call s
      (s.set ctx.slot (e.output (e.decode (f e.request)))) 0 [e.request] := by
  refine .call ⟨ready, ?_, ?_⟩
  · rw [e.request_payload]
    exact wire
  · rw [e.decode_bits]

abbrev Numberings (d : ℕ) := ∀ q : Request d, Numbering q

namespace Numberings

variable (e : Numberings d)

def solve (f : StringSolver d) : StringSolver d :=
  fun q => (e q).decode (f (e q).request)

def trace (qs : List (Request d)) : List (Request d) :=
  qs.map fun q => (e q).request

theorem short (hf : Compressed f) : Compressed (e.solve f) :=
  fun q => (e q).solve_short hf

theorem dominated (qs : List (Request d)) : Dominated (e.trace qs) qs where
  count := (List.length_map _).le
  fits := by
    intro w h t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact (e q).request_fits.mpr (h q hq)

end Numberings

namespace Dominated

variable {qs rs ts us : List (Request d)}

theorem trans (h : Dominated qs rs) (k : Dominated rs ts) : Dominated qs ts :=
  ⟨h.count.trans k.count, fun w hw => h.fits w (k.fits w hw)⟩

theorem append (h : Dominated qs rs) (k : Dominated ts us) :
    Dominated (qs ++ ts) (rs ++ us) where
  count := by simpa only [List.length_append] using Nat.add_le_add h.count k.count
  fits := by
    intro w hw q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.fits w (fun t ht => hw t (List.mem_append_left _ ht)) q hq
    · exact k.fits w (fun t ht => hw t (List.mem_append_right _ ht)) q hq

theorem nil (qs : List (Request d)) : Dominated [] qs :=
  ⟨Nat.zero_le _, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩

end Dominated

end GI.Graph
