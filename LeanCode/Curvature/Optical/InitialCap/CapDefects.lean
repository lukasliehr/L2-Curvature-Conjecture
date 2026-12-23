import Curvature.Optical.InitialCap.Defects
import Curvature.Optical.InitialCap.Preparation

/-!
# Angular defects of the physical normal on the cap

Lemma `st:fd062-3:cap-defects`. The threshold and the constants depend only on the choices of the
preparation. The pointwise bounds are those of the selected physical graph. On a ball they are
integrated over the area of a graph with small slope. The bound for the tangential differential
of `d_ω b₀` on a whole level is a supremum over the levels of the selected graph.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-- The conclusions of the defect lemma for one slice of size `η`. The three unit vectors `e`,
`a`, `b` are independent, so the first three terms are the sum of three suprema. -/
structure CapDefects (C : Slice) (Cdata Cc : ℝ) (Cr : ℝ → ℝ) (η : ℝ) : Prop where
  smooth : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ C.u
  regular : ∀ x w, Dx C.u w x ≠ 0
  level : ∀ w v, Nonempty (Section C.u w v)
  slope : ∀ w v (S : Section C.u w v) y, ‖fderiv ℝ S.f y‖ ≤ 1/2
  lapse_smooth : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ (fun z : Ambient × Sphere => C.b z.2 z.1)
  normal_smooth : ContMDiff 𝒜 𝓘(ℝ,Ambient) ∞ (fun z : Ambient × Sphere => C.N z.2 z.1)
  metric : ∀ x, ‖C.g x - 1‖ ≤ Cdata * η
  pointwise : ∀ w x (e a b : planeAt w), ‖e‖ = 1 → ‖a‖ = 1 → ‖b‖ = 1 →
    ‖C.N w x + w.val‖ + ‖C.W w x e + e.val‖ + ‖C.normalHessian w x a b - ⟪a,b⟫ • w.val‖ +
      |Real.log (C.b w x)| + C.logLength w x + C.angularLength w x + C.gramLength w x ≤ Cc * η
  ball : ∀ w v (S : Section C.u w v) (y : Ambient) (ρ : ℝ), 0 < ρ →
    S.two (C.angularLength w) (ball y ρ) + S.two (C.gramLength w) (ball y ρ) ≤
      ENNReal.ofReal (Cr ρ * η)
  whole : ∀ w v (S : Section C.u w v),
    S.two (C.lapseLength w) univ ≤ ENNReal.ofReal (Cc * η)

/-- A bounded scalar on the part of a section in a ball. -/
theorem Section.two_ball {C : Slice} {w : Sphere} {v : ℝ} (S : Section C.u w v)
    (hc : ∀ x, EntireGraph.Comparable (C.g x)) (hl : ∀ y, ‖fderiv ℝ S.f y‖ ≤ 1/2)
    {F : Ambient → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M) (y : Ambient) {ρ : ℝ}
    (hr : 0 < ρ) : S.two F (Metric.ball y ρ) ≤
      ENNReal.ofReal (√(EntireGraph.areaBound (1/2) * π) * ρ * M) := by
  have hb := (EntireGraph.balls S.orthogonal C.metric.positive hc S.smooth hl y hr).1
  have hb' := EntireGraph.areaBound_pos (1/2)
  have hm : S.area C.g (Metric.ball y ρ) ≤
      ENNReal.ofReal (EntireGraph.areaBound (1/2) * π * ρ^2) := by
    have hx : Measurable S.X := S.X_smooth.continuous.measurable
    refine le_trans (le_of_eq ?_) hb
    have he : S.X ⁻¹' (EntireGraph.P S.Q S.f ∩ Metric.ball y ρ) = S.X ⁻¹' Metric.ball y ρ :=
      Set.ext fun z => ⟨fun h => h.2,fun h => ⟨⟨z,rfl⟩,h⟩⟩
    change (EntireGraph.chartArea S.Q C.g S.f).map S.X _ =
      (EntireGraph.chartArea S.Q C.g S.f).map S.X _
    rw [Measure.map_apply hx measurableSet_ball,Measure.map_apply hx
      ((EntireGraph.closed S.orthogonal S.smooth).measurableSet.inter measurableSet_ball),he]
  have h := eLpNorm_le_of_ae_bound (p := 2) (μ := (S.area C.g).restrict (Metric.ball y ρ))
    (f := F) (C := M) (Eventually.of_forall hF)
  refine h.trans ?_
  rw [Measure.restrict_apply_univ]
  have hq : (2:ℝ≥0∞).toReal⁻¹ = 1/2 := by norm_num
  rw [hq,ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left ?_ _
  refine (ENNReal.rpow_le_rpow hm (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Lemma `st:fd062-3:cap-defects`. -/
theorem cap_defects (P : Choices p) :
    ∃ (ηg Cc : ℝ) (Cr : ℝ → ℝ), ηg ∈ Ioc (0:ℝ) (min p.η₁ P.threshold) ∧ 0 < Cc ∧
      (∀ ρ, 0 < ρ → 0 < Cr ρ) ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame)
        {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x),
        0 < D.d.η.toReal → D.d.η.toReal ≤ ηg →
          CapDefects (slice P D hs B hn hp) P.strip.Cdata Cc Cr D.d.η.toReal := by
  obtain ⟨L,δ,hL,hδ,hLδ,hb⟩ := bridge_seed P
  have hd := P.strip.one
  set d := P.strip.Cdata
  set a := √(EntireGraph.areaBound (1/2) * π)
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos (EntireGraph.areaBound_pos _) Real.pi_pos)
  refine ⟨min p.η₁ δ,12*L+4*d,fun ρ => a*ρ*(9*L+4*d),
    ⟨lt_min p.eta_range.1 hδ.1,min_le_min_left _ hδ.2⟩,by positivity,fun ρ hr => by positivity,?_⟩
  intro D hs B n hn hp hη hη'
  obtain ⟨r₀,R,hR⟩ := hb D hs B hη (hη'.trans (min_le_right _ _))
  set η := D.d.η.toReal
  set C := slice P D hs B hn hp
  let r : Bounds.Regular C.g C.u := R.toRegular
  have hsm : L*η ≤ 1/4 := hR.small
  have hLη : 0 ≤ L*η := by positivity
  have hdη : 0 ≤ d*η := by positivity
  have hmet (x) : ‖C.g x - 1‖ ≤ d*η := by
    have hc : Continuous fun y => D.h y - 1 := D.physical_smooth.1.continuous.sub continuous_const
    have h₀ : Annulus.Preparation.sup D.h ≤ ENNReal.ofReal (d*η) :=
      ((le_self_add.trans le_self_add).trans le_self_add).trans (P.strip.normalized D).low
    rw [Annulus.Preparation.sup,← Sobolev.continuous_sup_eq_eLpNorm hc] at h₀
    have hx := (le_iSup (fun y => ‖D.h y - 1‖ₑ) x).trans h₀
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hdη).mp hx
  have he (w x) : ShellPointwise.errors r w x ≤ L*η := (hR.bounds w).physical x
  have hslope (w v) (S : Section C.u w v) (y) : ‖fderiv ℝ S.f y‖ ≤ 1/2 :=
    (S.slope_le C.seed hsm (hR.close w) y).trans (by linarith)
  have hang (w x) : C.angularLength w x ≤ 4*(L*η) := angular_le C r w x (R.comparable x) (he w x)
  have hgram (w x) : C.gramLength w x ≤ 4*(d*η) + 5*(L*η) :=
    gram_le C r w x (he w x) hsm (hmet x)
  refine ⟨C.seed,R.regular,fun w v => ⟨bridge_section R w v⟩,hslope,(bridge_smooth C r).1,
    (bridge_smooth C r).2,hmet,?_,?_,?_⟩
  · intro w x e a b h₁ h₂ h₃
    have hs := errors_split C r w x (he w x)
    have k₀ : ‖C.N w x + w.val‖ = ‖normalError C r w x‖ := by
      rw [normal_defect C r,norm_neg]
    have k₁ := first_le C r w x e h₁
    have k₂ := second_le C r w x a b h₂ h₃
    have k₃ := log_le C r w x (he w x) hsm
    have k₄ := hs.2.1
    have k₅ := hang w x
    have k₆ := hgram w x
    rw [k₀]
    linarith
  · intro w v S y ρ hr
    have h₁ := S.two_ball R.comparable (hslope w v S) (M := 4*(L*η))
      (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (hang w x)) y hr
    have h₂ := S.two_ball R.comparable (hslope w v S) (M := 4*(d*η) + 5*(L*η))
      (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (hgram w x)) y hr
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro w v S
    have hw : C.lapseLength w = ShellPointwise.dPa r w := funext fun x => lapse_eq C r w x
    rw [Section.two,Measure.restrict_univ,hw]
    refine (bridge_trace R S _ 2).trans ((le_add_left le_rfl).trans ((hR.bounds w).trace.trans ?_))
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end Curvature.Optical.InitialCap
