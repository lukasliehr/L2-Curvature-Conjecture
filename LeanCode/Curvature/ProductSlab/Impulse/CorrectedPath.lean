import Curvature.ProductSlab.Impulse.CorrectedSource
import Curvature.ProductSlab.Completed.PathUnique

/-!
# The completed wave from a corrected source

For `st:fd161-2:correction`. The path `A(·)h_in + Z_IF̂` has the left data z, the velocity equation
and the source F, so it is the completed wave from `(z,F)`, by uniqueness of Cauchy paths. At every
time c its coefficient is `A(c)⁻¹z_c = h_in + ∫_{[a,c)}h_s(F̂)ds`. The restriction of the corrected
source to a later interval is the corrected source there, since the births before c contribute the
residual of this coefficient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology

noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Graph)
open Wave.Normal

/-- The sum of two graph paths solves the wave equation with the sum of the sources. -/
theorem WaveEquation.add_path {a b Λ : ℝ} {η : Ioc (0:ℝ) 1} {N : NormalMetric a b Λ}
    {z y : C(Icc a b, Graph η)} {F K : HomForcing a b}
    (h₁ : WaveEquation N (graphPosition N.lt.le z) (graphVelocity N.lt.le z) fun t => (F t).value)
    (h₂ : WaveEquation N (graphPosition N.lt.le y) (graphVelocity N.lt.le y)
      fun t => (K t).value) : WaveEquation N (graphPosition N.lt.le (z + y))
        (graphVelocity N.lt.le (z + y)) fun t => ((F + K) t).value where
  time := by
    have c₁ := Impulse.Source.add (Impulse.position_curve N.lt.le z).source
      (Impulse.position_curve N.lt.le y).source
    have c₂ := Impulse.Source.add (Impulse.lapse_curve N N.lt.le z).source
      (Impulse.lapse_curve N N.lt.le y).source
    rw [← Impulse.strip_congr_source c₁.1 (.of_forall fun t => Impulse.position_add N.lt.le z y t),
      c₁.2,Impulse.deriv_add,h₁.time,h₂.time,← c₂.2]
    exact Impulse.strip_congr_source c₂.1 (.of_forall fun t => Impulse.lapse_add N N.lt.le z y t)
  box := by
    have c₁ := Impulse.Source.add (Impulse.position_curve N.lt.le z).source
      (Impulse.position_curve N.lt.le y).source
    have c₃ := Impulse.Source.add (hom_source F) (hom_source K)
    rw [← Impulse.strip_congr_source c₁.1 (.of_forall fun t => Impulse.position_add N.lt.le z y t),
      c₁.2,Impulse.box_add,h₁.box,h₂.box,← c₃.2]
    exact Impulse.strip_congr_source c₃.1 (Impulse.source_add F K)

namespace Impulse.ShortData

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X) (W : Window S)

/-- The path `A(·)h_in + Z_IF̂` on the window as a bounded linear map of `(z,F)`. -/
def solution (z : Graph (chartWeight η)) (F : HomForcing W.a W.b) :
    C(Icc W.a W.b, Graph (chartWeight η)) :=
  (P.impulse.path (P.initial W z)).comp (windowIn W) +
    P.impulse.impulsePath W (P.corrected W (z,F))

variable (z : Graph (chartWeight η)) (F : HomForcing W.a W.b)

/-- The formula `z_c = A(c)p(c)` with `p(c) = h_in + ∫_{[a,c)}h_s(F̂)ds`. -/
theorem solution_coefficient (c : Icc W.a W.b) : P.solution W z F c = P.impulse.A (windowIn W c)
    (P.initial W z + ∫ s in Ico W.a c, P.impulse.birth (P.corrected W (z,F)) s) := by
  rw [map_add]
  exact congrArg (P.impulse.A (windowIn W c) (P.initial W z) + ·)
    ((P.impulse.impulsePath_apply W (P.corrected W (z,F)) c).trans
      (mask_prefix (P.impulse.birth_source _) c.2.2 (P.impulse.A (windowIn W c))))

/-- The coefficient of the state at the time c. -/
theorem solution_inverse (c : Icc W.a W.b) :
    (P.impulse.A (windowIn W c)).inverse (P.solution W z F c) =
      P.initial W z + ∫ s in Ico W.a c, P.impulse.birth (P.corrected W (z,F)) s := by
  rw [solution_coefficient]
  exact (P.impulse.inverse.1 _).inverse_apply_self _

theorem solution_initial : P.solution W z F (windowLeft W) = z := by
  have h₀ : ∫ s in Ico W.a (windowLeft W : ℝ), P.impulse.birth (P.corrected W (z,F)) s = 0 := by
    change ∫ s in Ico W.a W.a, _ = 0
    rw [Ico_self,setIntegral_empty]
  rw [solution_coefficient,h₀,add_zero]
  exact (P.impulse.inverse.1 _).self_apply_inverse z

/-- The path solves the wave equation with the source F on the interior of the window. -/
theorem solution_equation : WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub)
    (graphPosition W.lt.le (P.solution W z F)) (graphVelocity W.lt.le (P.solution W z F))
      fun t => (F t).value := by
  have h₁ := window_transfer W (P.impulse.waveEquation (P.initial W z))
  have h₂ := h₁.add_path (P.impulse.window_equation W (P.corrected W (z,F)))
  have he : shrink W.sub (P.impulse.source (P.initial W z)) + (P.corrected W (z,F) +
      P.impulse.impulseSource W (P.corrected W (z,F))) = F := by
    rw [P.corrected_eq W z F]
    exact add_sub_cancel _ F
  rwa [he] at h₂

/-- Every Cauchy path with the data z at a, the velocity equation and the source F is the path
`A(·)h_in + Z_IF̂`, also in the energy space or with another graph weight. -/
theorem solution_unique {η' : Ioc (0:ℝ) 1} {φ U : ℝ → Space → ℂ}
    (hc : CauchyPath W.a W.b η' φ U)
    (hw : WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub) φ U fun t => (F t).value)
    (h₀ : φ W.a =ᵐ[volume] (Graph.position z).value)
    (h₁ : U W.a =ᵐ[volume] (Graph.velocity z).value) : ∀ t ∈ Icc W.a W.b,
      φ t =ᵐ[volume] graphPosition W.lt.le (P.solution W z F) t ∧
        U t =ᵐ[volume] graphVelocity W.lt.le (P.solution W z F) t := by
  have hs := P.solution_equation W z F
  have hl : projIcc W.a W.b W.lt.le W.a = windowLeft W := projIcc_left W.lt.le
  have e₀ : graphPosition W.lt.le (P.solution W z F) W.a = (Graph.position z).value := by
    rw [graphPosition,hl,solution_initial]
  have e₁ : graphVelocity W.lt.le (P.solution W z F) W.a = (Graph.velocity z).value := by
    rw [graphVelocity,hl,solution_initial]
  exact path_unique hc (graph_cauchy W.lt.le (P.solution W z F)) hw.time hs.time
    (hw.box.trans hs.box.symm) (left_mem_Icc.mpr W.lt.le) (h₀.trans (.of_eq e₀.symm))
      (h₁.trans (.of_eq e₁.symm))

variable {W}

/-- The residual map on a later interval. The births before it contribute the residual of the
integral of their coefficients. -/
theorem residual_shrink {V : Window S} (hV : Icc V.a V.b ⊆ Icc W.a W.b) (G : HomForcing W.a W.b) :
    shrink hV (P.impulse.impulseSource W G) =
      P.impulse.windowR V (∫ s in Ico W.a V.a, P.impulse.birth G s) +
        P.impulse.impulseSource V (shrink hV G) := by
  have hi := P.impulse.birth_source G
  have h₁ : shrink hV (P.impulse.impulseSource W G) =
      ∫ s, masked ℂ id s (P.impulse.windowR V (P.impulse.birth G s)) ∂stripTime W.a W.b := by
    rw [P.impulse.impulseSource_apply W G,← (shrink hV).integral_comp_comm
      (cuts_integrable (P.impulse.windowR W) hi)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    refine (shrink_masked hV s _).trans (congrArg (masked ℂ id s) ?_)
    exact shrink_shrink W.sub hV (P.impulse.R (P.impulse.birth G s))
  rw [h₁,cuts_split (P.impulse.windowR V) hV V.lt.le hi,P.impulse.impulseSource_apply V]
  refine congrArg (_ + ·) (integral_congr_ae ?_)
  filter_upwards [P.impulse.birth_congr (shrink_ae hV G)] with s hs
  rw [hs]

/-- The corrected source of a later interval with the state at its left end is the restriction of
the corrected source. -/
theorem corrected_shrink {V : Window S} (hV : Icc V.a V.b ⊆ Icc W.a W.b) :
    P.corrected V (P.solution W z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩,shrink hV F) =
      shrink hV (P.corrected W (z,F)) := by
  symm
  rw [← corrected_iff]
  set G := P.corrected W (z,F) with hG
  have h₁ : P.initial V (P.solution W z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩) =
      P.initial W z + ∫ s in Ico W.a V.a, P.impulse.birth G s :=
    P.solution_inverse W z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩
  have h₂ := congrArg (shrink hV) (P.corrected_eq W z F)
  rw [map_add,map_sub,← hG,P.residual_shrink hV G] at h₂
  have h₃ : shrink hV (P.impulse.windowR W (P.initial W z)) =
      P.impulse.windowR V (P.initial W z) :=
    shrink_shrink W.sub hV (P.impulse.R (P.initial W z))
  rw [h₁,map_add,← sub_sub,← h₃,← h₂]
  abel

end Impulse.ShortData

end Curvature.ProductSlab
