import Tool.Equiv

namespace Tool
open Preliminaires Specification Procedure Compute

example (Γ₀ : CSystem sig var Unit) :
    (⟨(), (testFo Γ₀).1⟩ : Sigma var) ∉ xVars (ofCSystemW (testW Γ₀) Γ₀) := by
  refine not_mem_xVars_encodedOf (by simp [testFo]; omega) fun z hz hc => ?_
  have hgap := testFo_lt_maxVar_withTestCS Γ₀
  simp only [testFo, testW, Wof] at hc hgap
  trace_state
  omega

end Tool
