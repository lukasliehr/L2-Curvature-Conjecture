import Curvature.Optical.Buffer.Assembly.Shear
import Curvature.Optical.MassiveShear.Prefix.Massive

/-!
# Angular sectors and caps on the original prepared slab

`st:a19-angular-assembly:main`. The thresholds, the cap size `c_{*,0}` with its three margins and
all constants are chosen from the assembly choices, the exponents and `r_*`, `d₀`. For every
assembly input within the thresholds the records of both normalized increasing phases satisfy the
localized shear estimates, the torsion estimates, the symbol estimates with the bounds of `-□u`, and
the fixed time and centre-ray cap estimates, with the same constants. The records are formed for
each cap size `c_* ≤ c_{*,0}` and each dyadic index.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- `st:a19-angular-assembly:main`. The two buffers are those of `u₋(t,x,ω)` and `-u₊(t,x,-ω)`. The
record `K.SectorEstimates` contains `|b-1| ≤ 1/128`, `c = -□u`, the comparison of `dV` with `dt dμ`
and the estimates (2), (3) and (4). -/
theorem angular_assembly (P : AssemblyChoices p) (F : CapChoices) :
    ∃ (hstar ηstar c₀ Cs Cζ Cσ C B₀ C₁ Kr : ℝ) (Ca : ℝ → ℝ),
      (hstar ∈ Ioc (0:ℝ) 1 ∧ ηstar ∈ Ioc (0:ℝ) 1 ∧ c₀ ∈ Ioc (0:ℝ) 1) ∧
      (c₀ ≤ 1/512 ∧ 192*C₁*Real.exp Kr*c₀ ≤ F.r ∧ 2*C₁*Real.exp Kr*c₀ ≤ 1) ∧
      (0 < Cs ∧ 1 ≤ B₀ ∧ B₀ ≤ C₁ ∧ 1 ≤ Kr) ∧
      ∀ {S h η ε : ℝ} (D : AssemblyInput P S h η ε) (hh : h ≤ min hstar (P.Ko*η)), η ≤ ηstar →
        c₀ ≤ aperture P.toPreparation P.I₀ ∧
        ((D.toPrefix (hh.trans (min_le_right _ _))).buffer = D.buffer ∧
          (D.toPrefix (hh.trans (min_le_right _ _))).broad = D.broad ∧
            P.angularChoices.Kb = P.Ko ∧ D.buffer.cap.d.η.toReal = ε ∧ ε ∈ Icc 0 η) ∧
        (∀ x, P.ϑ x = P.step.φ (‖x‖/P.R - 3)) ∧
        ∀ B : PreparedBuffer P.toPreparation S h η P.I₀,
          B = D.buffer ∨ B = D.buffer.reflectedBuffer → ∀ cs ∈ Ioc 0 c₀, ∀ j : ℕ,
            ∃ K : AngularCap P.toPreparation F S h η P.I₀ cs j, K.toPreparedBuffer = B ∧
              ((∀ x ∈ tsupport P.ι, outputCut P.R =ᶠ[𝓝 x] 1) ∧
                (∀ x, outputCut P.R x ∈ Icc (0:ℝ) 1) ∧
                (tsupport fun p : ℝ × Space => outputCut P.R p.2) ∩ Icc 0 S ×ˢ univ ⊆ K.inner) ∧
              K.ShearEstimates Cs ∧ K.SectorEstimates Cζ Cσ Ca C B₀ C₁ Kr := by
  obtain ⟨_,_,_,_,Cs,_,H⟩ := MassiveShear.Prefix.localized_massive P.angularChoices P.sharp
  obtain ⟨hstar,ηstar,c₀,Cζ,Cσ,C,B₀,C₁,Kr,Ca,h₁,h₂,h₃,h₄⟩ := assembly_of_massive P F H
  exact ⟨hstar,ηstar,c₀,Cs,Cζ,Cσ,C,B₀,C₁,Kr,Ca,h₁,h₂,⟨H.positive,h₃⟩,h₄⟩

end Curvature.Optical.Buffer
