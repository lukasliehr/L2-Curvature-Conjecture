import Curvature.ProductSlab.Impulse.CorrectedPath

/-!
# A single correction on a later interval

Lemma `st:fd161-2:correction`. For the state z at the left end of `I = [a,b]` and a source F the
corrected source F̂ solves `F̂ + K_IF̂ = F - (RA(a)⁻¹z)|_I`. The completed wave from `(z,F)` is
`A(·)h_in + Z_IF̂`. The corrected source of a later interval, with the state and the source of this
wave there, is the restriction of F̂. One representative of F̂ therefore serves all later intervals.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse.ShortData

open Angular (Space)
open Restart.Completed (HomOne Graph)
open Wave.Normal

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X) (W : Window S)
    (z : Graph (chartWeight η)) (F : HomForcing W.a W.b)

/-- The graph path with the data z and the source F is unique. -/
theorem solution_path {y : C(Icc W.a W.b, Graph (chartWeight η))} (h₀ : y (windowLeft W) = z)
    (hw : WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub) (graphPosition W.lt.le y)
      (graphVelocity W.lt.le y) fun t => (F t).value) : y = P.solution W z F := by
  have hs := P.solution_equation W z F
  have hl : projIcc W.a W.b W.lt.le W.a = windowLeft W := projIcc_left W.lt.le
  have e₀ : graphPosition W.lt.le y W.a = (Graph.position z).value := by
    rw [graphPosition,hl,h₀]
  have e₁ : graphVelocity W.lt.le y W.a = (Graph.velocity z).value := by
    rw [graphVelocity,hl,h₀]
  have hu := P.solution_unique W z F (graph_cauchy W.lt.le y) hw (.of_eq e₀) (.of_eq e₁)
  have h₁ := strip_congr_source (position_curve W.lt.le y).source
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (hu t ht).1)
  exact graph_ext (h.slab.toNormalMetric.restrict W.lt W.sub) h₁
    (hw.time.symm.trans ((congrArg _ h₁).trans hs.time))

/-- Lemma `st:fd161-2:correction`. The map `P.corrected W` is linear and continuous in `(z,F)`. The
completed wave from `(z,F)` is the unique graph path with the state z at a, the velocity equation
and the source F. It is also the only Cauchy path of any graph weight or of the energy space with
these data. -/
theorem correction :
    (∀ G : HomForcing W.a W.b, G + P.impulse.impulseSource W G =
      F - shrink W.sub (P.impulse.R (P.initial W z)) ↔ G = P.corrected W (z,F)) ∧
    ((∀ t, P.solution W z F t = P.impulse.A (windowIn W t) (P.initial W z) +
        P.impulse.impulsePath W (P.corrected W (z,F)) t) ∧
      P.solution W z F (windowLeft W) = z ∧
      WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub)
        (graphPosition W.lt.le (P.solution W z F)) (graphVelocity W.lt.le (P.solution W z F))
          (fun t => (F t).value) ∧
      (∀ y : C(Icc W.a W.b, Graph (chartWeight η)), y (windowLeft W) = z →
        WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub) (graphPosition W.lt.le y)
          (graphVelocity W.lt.le y) (fun t => (F t).value) → y = P.solution W z F) ∧
      ∀ (η' : Ioc (0:ℝ) 1) (φ U : ℝ → Space → ℂ), CauchyPath W.a W.b η' φ U →
        WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub) φ U (fun t => (F t).value) →
        φ W.a =ᵐ[volume] (Graph.position z).value → U W.a =ᵐ[volume] (Graph.velocity z).value →
        ∀ t ∈ Icc W.a W.b, φ t =ᵐ[volume] graphPosition W.lt.le (P.solution W z F) t ∧
          U t =ᵐ[volume] graphVelocity W.lt.le (P.solution W z F) t) ∧
    ‖P.initial W z‖ₑ + ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth (P.corrected W (z,F)) s‖ₑ ≤
      ENNReal.ofReal (P.C_i * (1 + 2 * P.q W)) *
        (ENNReal.ofReal (P.impulse.cap (windowIn W (windowLeft W)) z) +
          ENNReal.ofReal P.M_n * sliceMass D.toFramed W F) ∧
    (∀ c : Icc W.a W.b, IntegrableOn (P.impulse.birth (P.corrected W (z,F))) (Ico W.a c) ∧
      (P.impulse.A (windowIn W c)).inverse (P.solution W z F c) =
        P.initial W z + ∫ s in Ico W.a c, P.impulse.birth (P.corrected W (z,F)) s) ∧
    ∀ (V : Window S) (hV : Icc V.a V.b ⊆ Icc W.a W.b),
      P.corrected V (P.solution W z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩,shrink hV F) =
        shrink hV (P.corrected W (z,F)) ∧
      ∀ g : ℝ → HomOne, g =ᵐ[stripTime W.a W.b] P.corrected W (z,F) → g =ᵐ[stripTime V.a V.b]
        P.corrected V (P.solution W z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩,shrink hV F) := by
  refine ⟨fun G => P.corrected_iff W z F,⟨fun t => rfl,P.solution_initial W z F,
    P.solution_equation W z F,fun y h₀ hw => P.solution_path W z F h₀ hw,
    fun η' φ U hc hw h₀ h₁ => P.solution_unique W z F hc hw h₀ h₁⟩,P.corrected_mass W z F,
    fun c => ⟨?_,P.solution_inverse W z F c⟩,fun V hV => ⟨P.corrected_shrink z F hV,
      fun g hg => ?_⟩⟩
  · exact IntegrableOn.mono_set (t := Icc W.a W.b) (P.impulse.birth_source (P.corrected W (z,F)))
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right c.2.2))
  · rw [P.corrected_shrink z F hV]
    exact (hg.filter_mono (ae_mono (time_mono hV))).trans
      (shrink_ae hV (P.corrected W (z,F))).symm

end Curvature.ProductSlab.Impulse.ShortData
