import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Compact supports relative to open domains

For `st:initial-dd:setting`, take the closure of the nonzero set
in the indicated domain. Its compactness keeps the extended function
identically zero near every point outside the domain.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Ambient} {F : Ambient → E} {n : ℕ∞ω}

def support (Ω : Set Ambient) (F : Ambient → E) :=
  Ω ∩ closure (Ω ∩ Function.support F)

def extend (Ω : Set Ambient) (F : Ambient → E) := Ω.indicator F

omit [NormedSpace ℝ E] in
theorem extended_support (hc : IsCompact (support Ω F)) :
    tsupport (extend Ω F) = support Ω F := by
  rw [tsupport,extend,support_indicator]
  exact Subset.antisymm
    (closure_minimal (fun x hx => ⟨hx.1,subset_closure hx⟩) hc.isClosed) inter_subset_right

theorem extended_regular (ho : IsOpen Ω) (hc : IsCompact (support Ω F)) (hf : ContDiffOn ℝ n F Ω) :
    ContDiff ℝ n (extend Ω F) ∧ HasCompactSupport (extend Ω F) ∧
      EqOn (extend Ω F) F Ω := by
  have he : EqOn (extend Ω F) F Ω := fun _ hx => indicator_of_mem hx _
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,?_,he⟩
  · by_cases hx : x ∈ Ω
    · exact (hf.contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (ho.mem_nhds hx))
    · have h₀ : x ∉ tsupport (extend Ω F) := by
        rw [extended_support hc]
        exact fun h => hx h.1
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h₀)
  · change IsCompact (tsupport (extend Ω F))
    rwa [extended_support hc]

end Curvature.Initial.Double
