import Curvature.Optical.Buffer.Assembly.Input
import Curvature.Optical.Buffer.Assembly.Reflection
import Curvature.Optical.Buffer.Assembly.Sectors

/-!
# The angular assembly for both normalized phases, up to the localized shear

The statement of `st:a19-angular-assembly:main` for the inputs of `st:fm115-2:assembly-input`,
without its first estimate. The thresholds `h_m`, `η_m` and the coefficient `C_s` are those of the
localized massive lemma `st:fd115-2:massive`, which enters as the hypothesis `H` on the residual of
the split. The input gives the angular prefix with `K_b = K_o`. The estimates for the phase
`-u₊(t,x,-ω)` are those of the reflected prefix, with the same constants.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The angular assembly up to the localized shear estimates. The hypothesis H is the part of
`st:fd115-2:massive` which enters the ray input. -/
theorem assembly_of_residual (P : AssemblyChoices p) (F : CapChoices) {hm ηm Cs : ℝ}
    (h0 : 0 < hm) (h1 : 0 < ηm) (hs : 0 ≤ Cs)
    (H : ∀ {S h η : ℝ} (D : AngularPrefix P.angularChoices S h η), h ≤ min P.hs hm →
      η ≤ min P.ηs ηm → D.Residual Cs) :
    ∃ (hstar ηstar c₀ Cζ Cσ C B₀ C₁ Kr : ℝ) (Ca : ℝ → ℝ),
      (hstar ∈ Ioc (0:ℝ) 1 ∧ ηstar ∈ Ioc (0:ℝ) 1 ∧ c₀ ∈ Ioc (0:ℝ) 1) ∧
      (c₀ ≤ 1/512 ∧ 192*C₁*Real.exp Kr*c₀ ≤ F.r ∧ 2*C₁*Real.exp Kr*c₀ ≤ 1) ∧
      (1 ≤ B₀ ∧ B₀ ≤ C₁ ∧ 1 ≤ Kr) ∧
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
              K.SectorEstimates Cζ Cσ Ca C B₀ C₁ Kr := by
  obtain ⟨c₀,Cζ,Cσ,C,B₀,C₁,Kr,Ca,⟨k0,k1,k2,k3⟩,⟨k4,k5,-,k6⟩,hb⟩ :=
    AngularPrefix.sector_estimates P.angularChoices F hs
  have e1 : (0:ℝ) < 1/(128*129) := by norm_num
  have e2 : (0:ℝ) < 1/64 := by norm_num
  refine ⟨min (1/(128*129)) hm,min (1/64) ηm,c₀,Cζ,Cσ,C,B₀,C₁,Kr,Ca,
    ⟨⟨lt_min e1 h0,(min_le_left _ _).trans (by norm_num)⟩,
      ⟨lt_min e2 h1,(min_le_left _ _).trans (by norm_num)⟩,k0,k1.trans (by norm_num)⟩,
        ⟨k1,k2,k3⟩,⟨k4,k5,k6⟩,fun {S h η ε} D hh hη => ?_⟩
  have g1 : h ≤ P.Ko*η := hh.trans (min_le_right _ _)
  have g2 : h ≤ min (1/(128*129)) hm := hh.trans (min_le_left _ _)
  have g3 : h ≤ min P.hs hm := le_min D.sharpRay (g2.trans (min_le_right _ _))
  have g4 : η ≤ min P.ηs ηm := le_min D.sharpData (hη.trans (min_le_right _ _))
  have g5 : h ≤ 1/(128*129) := g2.trans (min_le_left _ _)
  have g6 : η ≤ 1/64 := hη.trans (min_le_left _ _)
  have h2 := hb (D.toPrefix g1) g5 g6 (H _ g3 g4)
  have h3 := hb (D.toPrefix g1).reflect g5 g6 (H _ g3 g4)
  have h4 : c₀ ≤ aperture P.toPreparation P.I₀ := h2.1
  refine ⟨h4,⟨rfl,rfl,rfl,(D.toPrefix_spec g1).2.2.1,
    ⟨D.size_tests.1.1,D.size_tests.2.2.1.1⟩⟩,fun x => P.ϑ_apply x,?_⟩
  rintro B (rfl | rfl) cs hcs j
  · let K : AngularCap P.toPreparation F S h η P.I₀ cs j :=
      (D.toPrefix g1).capRecord F j ⟨hcs.1,hcs.2.trans h4⟩
    obtain ⟨-,g7,g8,g9⟩ := K.outputCut_spec
    exact ⟨K,rfl,⟨g8,g7,g9⟩,h2.2 K rfl hcs.2⟩
  · let K : AngularCap P.toPreparation F S h η P.I₀ cs j :=
      (D.toPrefix g1).reflect.capRecord F j ⟨hcs.1,hcs.2.trans h4⟩
    obtain ⟨-,g7,g8,g9⟩ := K.outputCut_spec
    exact ⟨K,rfl,⟨g8,g7,g9⟩,h3.2 K rfl hcs.2⟩

end Curvature.Optical.Buffer
