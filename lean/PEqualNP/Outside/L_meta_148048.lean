import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148048

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.and, [4, 9]⟩], 10⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem size0 : C0.size ≤ 5 := by decide

theorem ev0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = ((18226067691968397312 : ℕ).testBit
      (PEqualNP.MetaComplexity.tableIndex x)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_148048

theorem PEqualNP.Outside.L_meta_148048 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226067691968397312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_148048.C0, PEqualNP.Outside.L_meta_148048.ok0,
    PEqualNP.Outside.L_meta_148048.size0, PEqualNP.Outside.L_meta_148048.ev0⟩
