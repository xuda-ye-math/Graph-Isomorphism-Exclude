module

public import Isomorphism.LogSquared.GraphRAM.Price
public import Isomorphism.LogSquared.WideRAM.Rates
public import GIMachine.Copy

@[expose] public section

/-! # From the degree register to the self-contained faithful request -/

set_option autoImplicit false
namespace GI.LogSquared.GraphRAM
open GI.RAM GI.Graph.FirstPlans GI.LogSquared.Wide.Wire

variable {f : Responses} (I : FaithfulPort f 41) {d : ℕ}

/-- Register 26 already contains the degree computed by the outer graph routine.
The copy prefixes the packet and restores the degree. All other words and memory
survive the call, including the live stack below register 71. -/
theorem faithful (hd : 5 ≤ d) :
    Block.Implements (.seq (copy 26 0 1) I.code)
      (port (Alternative.Direct.inner 42) (f d hd))
      (fee (fun x : Faithful.Input d => x.degree) (tariff I.a I.b d) d 13 1) := by
  rintro x s _ ⟨hs,hw,rfl⟩
  have h26 : s.reg 26 = Codec.nat.put d := hs.2
  change s.reg 0 = _ at hw
  have c := copy_exec s (i := 26) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    (hs.1.2 1 (.inl (by decide)))
  rw [h26,hw,Codec.nat_length] at c
  have r := I.run d hd x s (fun j hj => hs.1.2 j (.inr hj))
    ⟨hs.1.2 2 (.inl (by decide)), hs.1.2 3 (.inl (by decide)), hs.1.2 4 (.inl (by decide))⟩
  refine (c.within.seq r).mono ?_
  simp only [fee,pow_one,tariff]
  omega

end GI.LogSquared.GraphRAM
