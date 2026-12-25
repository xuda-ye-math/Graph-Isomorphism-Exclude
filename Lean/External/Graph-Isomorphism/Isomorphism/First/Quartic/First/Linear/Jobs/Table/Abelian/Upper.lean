module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Slice
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Together

@[expose] public section

/-!
# The upper radical solver as an ordered physical dialogue

Each row yields a fresh orbit packet, including repeated orbits.
The restriction program is run on each such packet. The last
operation intersects the whole vector of answers in the original
scope. The conclusion does not require correctness of the cells.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

theorem changeCommand (z : α → Place) (q u : ∀ i, (z i).Cmd)
    (eq : ∀ i, (z i).log (q i) = (z i).log (u i) ∧ (z i).out (q i) = (z i).out (u i))
    (live : Permit Γ z q) (next : Permit Γ z u → RunsAt Γ z u) : RunsAt Γ z q := by
  have port := live.restrict (fun i => (z i).used (u i)) (fun i w hw => by
    change w ∈ (z i).log (q i)
    rw [(eq i).1]
    exact hw)
  exact (next port).congr (fun i => congrArg (List.flatMap (z i).x.script) (eq i).1.symm)
    (fun i => (eq i).2.symm)

def Ground.wide (z : Ground r a) : Place :=
  ⟨⟨z.y.d,z.s,z.G,z.R,z.t,Prefix.rates z.rate a,z.f,z.script⟩,z.place.hd,z.H,z.S⟩

theorem Ready.wide {z : α → Ground r a} (k : Ready Γ z) :
    Labelled.Subsets.Data Γ (fun i => (z i).wide) :=
  ⟨k.home.size,k.home.gens,k.home.ambient⟩

namespace Board

variable (b : Board r a) (hk : b.z.kernel ≤ b.τ.toPerm.ker)

abbrev upper : b.z.place.Cmd := b.z.upper b.τ hk b.c
abbrev call (i : Fin b.n) : b.z.place.Cmd := (b.atPoint hk i).command
abbrev all : b.z.place.Cmd := Together.all b.z.wide (b.call hk)

theorem upper_eq :
    b.upper hk = Query.charge
      (OrbitSolver.setup b.n b.z.s * b.z.t.measure b.z.R ^ (Prefix.rates b.z.rate a).operation)
      (b.all hk) := rfl

theorem upper_trace : b.z.place.log (b.upper hk) = b.z.place.log (b.all hk) ∧
    b.z.place.out (b.upper hk) = b.z.place.out (b.all hk) := by
  rw [upper_eq]
  exact charged _ _ _

end Board

theorem Seen.upper {b : α → Board r a} (h : Seen Γ b) (aut : Family a)
    (hk : ∀ i, (b i).z.kernel ≤ (b i).τ.toPerm.ker)
    (live : Permit Γ (fun i => (b i).z.wide) (fun i => (b i).upper (hk i))) :
    RunsAt Γ (fun i => (b i).z.wide) (fun i => (b i).upper (hk i)) := by
  apply changeCommand (fun i => (b i).z.wide) _ (fun i => (b i).all (hk i)) (fun i => (b i).upper_trace (hk i)) live
  intro port
  apply together h.toReady.wide h.n (fun i => (b i).call (hk i)) port
  intro β Δ e inc j hj child
  exact ((h.weaken inc).point (fun i => hk (e i)) j hj).run aut ⟨child.size,child.good,@child.send⟩


end GI.Quartic.TableRAM.Primitive.Abelian

