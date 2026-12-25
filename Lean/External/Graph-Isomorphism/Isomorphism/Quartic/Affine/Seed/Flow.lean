module

public import Isomorphism.Quartic.Affine.Induced.Padding

@[expose] public section

/-!
# Giving a local computation the degree and its work allowance

Use the counting program to expose the quartic work scale and keep
the original input as its suffix. Register 26 continues to supply
the ambient parameter. A formula over both fields can then be run
within the same polynomial bound.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula GI.Quartic GI.Quartic.Inflation
open GI.RAM.QuarticProjection.Inflation GI.RAM.QuarticProjection.Inflation.Linear

variable {α : Type} {d N : α → ℕ} {k : ℕ}

theorem scaled (i : ℕ) (x y : α → Bits) (hd : ∀ a, 5 ≤ d a) (hN : ∀ a, 16 ≤ N a)
    (h : ∀ {Γ : Context α}, Word Γ x → Num Γ d →
      Num Γ (fun a => workScale (d a)) → Word Γ y) :
    Flow k d (fun a => capacity (d a) i (N a)) x y := by
  let expanded := fun a => Codec.nat.put (workScale (d a)) ++ x a
  let param := fun a => Codec.nat.put (d a)
  let Γ := Chief.pairPorts expanded param
  have hv : Word Γ param := Word.input Γ true
  have he : Word Γ expanded := Word.input Γ false
  have hg : Num Γ d := hv.headField.congr (fun a => by
    simpa only [List.append_nil,param] using field_zero (d a) [])
  have hw : Num Γ (fun a => workScale (d a)) := he.headField.congr (fun _ => field_zero _ _)
  have hx : Word Γ x := (he.afterFields (Num.const _ 1)).congr
    (fun _ => Restrict.after_one _ _)
  obtain ⟨p,A,b,r⟩ := Chief.assign (h hx hg hw) k 26 (by decide) (by omega)
  refine (Induced.padding i x hd hN).seq ⟨p,fun n => A*(n+1)^b,⟨A,b,fun _ => le_rfl⟩,?_⟩
  intro a n hn he s hv hs
  have h₂ : d a + 2 ≤ n := (degree_le_request (hd a)).trans
    ((request_le_work _).trans ((parameter_le i (hN a)).trans hn))
  exact r a s (n+1) hv hs (Nat.succ_le_succ he) (by
    change (Codec.nat.put (d a)).length + 1 ≤ n+1
    rw [Codec.nat_length]
    omega)

end GI.RAM.First.Quartic.Inflation.Affine.Seed
