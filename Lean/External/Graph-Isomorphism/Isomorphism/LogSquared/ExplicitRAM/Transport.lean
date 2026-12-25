module

public import Isomorphism.LogSquared.ExplicitRAM.Colors
public import Isomorphism.LogSquared.ExplicitRAM.Table
public import GIMachine.First.Align.Transport
public import GIMachine.First.Align.Project

@[expose] public section

/-!
# Point transport on a possibly nonfaithful row action

The second column chooses the same Schreier representatives as
the abstract action. The first column supplies their actual lifts.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

variable {ρ : ∀ i, RightAction (c i).denote (Fin (n i))}
    {a b : ∀ i, Fin (n i) → Bits}

theorem point {r s : ∀ i, Fin (n i)}
    (hv : Num Γ v) (hn : Num Γ n) (hg : Scan.Batch Γ (fun i => paired (c i) (ρ i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => output (c i) (Tables.transporter (numbered (c i))
      ((ρ i).comap (c i).project) (r i) (s i))) := by
  have H : Word Γ (fun i => Align.request (paired (c i) (ρ i)) (r i) (s i)) :=
    (hv.put.append (hn.put.append hg)).append
      ((hr.add (Num.const Γ 1)).put.append (hs.add (Num.const Γ 1)).put)
  apply (Align.transport_word H).congr
  intro i
  exact congrArg (Payload.cosetCodec (v i)).option.put
    (Align.projected (numbered (c i)) ((ρ i).comap (c i).project) (r i) (s i)
      (c i).group.subtype)

theorem strings (hv : Num Γ v) (hn : Num Γ n)
    (hg : Scan.Batch Γ (fun i => paired (c i) (ρ i)))
    (ha : Word Γ (fun i => (colors (n i)).put (a i)))
    (hb : Word Γ (fun i => (colors (n i)).put (b i))) :
    Cells Γ c (fun i => cell (c i) (ρ i) (a i) (b i)) := by
  intro β Δ f k hk r s hr hs
  have left := colorAt (a := fun i => a (f i)) (r := r) (ha.pull f k hk) hr
  have right := colorAt (a := fun i => b (f i)) (r := s) (hb.pull f k hk) hs
  have hit := point (c := fun i => c (f i)) (ρ := fun i => ρ (f i)) (r := r) (s := s)
    (hv.pull f k hk) (hn.pull f k hk) (Word.pull hg f k hk) hr hs
  apply (Word.iteEq (compareColors left right) (Num.const _ 1) hit (Word.bit _ false)).congr
  intro i
  simp only [cell,bit_eq]
  split <;> rfl

end GI.LogSquared.Explicit.Wire
end
