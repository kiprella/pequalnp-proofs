import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_3776 : (
¬ (let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 12, 17, 22, 24, 39, 41, 46, 51, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)
) := by
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 12, 17, 22, 24, 39, 41, 46, 51, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
  let pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.val
  let c (p : Fin 6 → Bool) : ZMod 2 :=
    if p = pt 1 ∨ p = pt 2 ∨ p = pt 12 then 1 else 0
  intro h
  change _ = rel at h
  have outside : pt 15 ∉ rel := by decide +kernel
  apply outside
  rw [← h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ (pt 15)).2
  exact ⟨Finset.mem_univ _, c, by decide +kernel, by decide +kernel⟩
