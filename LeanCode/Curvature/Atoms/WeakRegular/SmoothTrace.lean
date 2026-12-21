import Curvature.Atoms.WeakRegular.Face
import Curvature.Atoms.WeakRegular.Along.Pair

/-!
# Smoothness of the face contraction

In `st:strategyoftheproof:weakly-regular`, the face has boundary.
An arbitrary smooth local frame suffices to write down the trace using
the inverse Gram matrix, without constructing a smooth global frame.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

open Bundle FiberBundle
open scoped Bundle

local notation "B" => 𝓘(ℝ,F)

abbrev SmoothInput (V : ∀ p : M, TangentSpace A p) (U : Set M) :=
  ContMDiffOn A (A).tangent ∞ (fun p => TotalSpace.mk' E p (V p)) U

abbrev SmoothOutput (J : ModelWithCorners ℝ F K) (j : M → N)
    (X : Along J j) (U : Set M) :=
  ∀ r, ContMDiffOn A B ∞ (fun p => chartD J r (j p) (X p))
    (U ∩ j ⁻¹' (extChartAt J r).source)

variable {U : Set M} {V W : ∀ p : M, TangentSpace (𝓡∂ 3) p}
    {X Y : Along J j}

include h

theorem smooth_push (ho : IsOpen U) (hv : SmoothInput V U) :
    SmoothOutput J j (fun p => mfderiv A J j p (V p)) U := by
  intro r
  let D := U ∩ j ⁻¹' (extChartAt J r).source
  have hd : IsOpen D := ho.inter ((isOpen_extChartAt_source _).preimage h.smooth.continuous)
  have he : ContMDiffOn A B ∞ (extChartAt J r ∘ j) D :=
    contMDiffOn_extChartAt.comp h.smooth.contMDiffOn (fun _ hx => by rw [← extChartAt_source J]; exact hx.2)
  refine (smooth_direction hd he (hv.mono inter_subset_left)).congr ?_
  intro p hp
  rw [mfderiv_comp _ (mdifferentiableAt_extChartAt (by
      rw [← extChartAt_source J]; exact hp.2)) (h.smooth.mdifferentiable (by simp) p)]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem smooth_clock_normal (U : Set M) :
    SmoothOutput J j (fun p => normal J g t (j p)) U :=
  fun r => ((h.metric.toSmoothMetric.smooth_normal h.clock h.timelike).restricted_smooth
    h.smooth r).mono inter_subset_right

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem smooth_observer (ho : IsOpen U) (hx : SmoothOutput J j X U) (hy : SmoothOutput J j Y U) :
    ContMDiffOn A R ∞ (fun p => h.observer p (X p) (Y p)) U := by
  simp only [h.observer_apply]
  exact (h.smooth_pair_along ho hx hy).add ((contMDiffOn_const.mul
    (h.smooth_pair_along ho hx (h.smooth_clock_normal U))).mul
    (h.smooth_pair_along ho hy (h.smooth_clock_normal U)))

theorem smooth_faceMetric (ho : IsOpen U) (hv : SmoothInput V U) (hw : SmoothInput W U) :
    ContMDiffOn A R ∞ (fun p => h.faceMetric p (V p) (W p)) U := by
  simp only [h.faceMetric_apply]
  have hv' := h.smooth_push ho hv
  have hw' := h.smooth_push ho hw
  exact (h.smooth_pair_along ho hv' hw').add
    ((h.smooth_pair_along ho hv' (h.smooth_clock_normal U)).mul
      (h.smooth_pair_along ho hw' (h.smooth_clock_normal U)))

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] in
theorem faceMetric_nondegenerate (p : M) : (h.faceMetric p).Nondegenerate :=
  ⟨fun v hv => by_contra fun hn => (h.faceMetric_pos p v hn).ne' (hv v),
    fun v hv => by_contra fun hn => (h.faceMetric_pos p v hn).ne' (hv v)⟩

/-- Smoothness up to the caps for every trace whose entries are smooth
on smooth face vector fields. -/
theorem smooth_faceTrace (Q : ∀ p : M, LinearMap.BilinForm ℝ (TangentSpace A p))
    (hQ : ∀ {U : Set M} {V W : ∀ p : M, TangentSpace A p},
      IsOpen U → SmoothInput V U → SmoothInput W U →
        ContMDiffOn A R ∞ (fun p => Q p (V p) (W p)) U) :
    ContMDiff A R ∞ (fun p => h.faceTrace p (Q p)) := by
  intro p
  let e := trivializationAt E (fun q : M => TangentSpace A q) p
  let v := e.localFrame Bel.Boundary.basis.toBasis
  have hv : IsLocalFrameOn A E ∞ v e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet A ∞ Bel.Boundary.basis.toBasis
  let K (q : M) := Matrix.of fun i j => h.faceMetric q (v i q) (v j q)
  have he {q : M} (hq : q ∈ e.baseSet) :
      K q = LinearMap.BilinForm.toMatrix (hv.toBasisAt hq) (h.faceMetric q) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,hv.toBasisAt_coe,hv.toBasisAt_coe]
    rfl
  have hd (q : M) (hq : q ∈ e.baseSet) : (K q).det ≠ 0 := by
    rw [he hq]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp (h.faceMetric_nondegenerate q)
  have hk (i j) : ContMDiffOn A R ∞ (fun q => K q i j) e.baseSet :=
    h.smooth_faceMetric e.open_baseSet (hv.contMDiffOn i) (hv.contMDiffOn j)
  have hf : ContMDiffOn A R ∞
      (fun q => ∑ i, ∑ j, (K q)⁻¹ i j * Q q (v i q) (v j q)) e.baseSet := by
    refine contMDiffOn_finsetSum fun i _ => contMDiffOn_finsetSum fun j _ => ?_
    exact (FaceTrace.smooth_inverse hk hd i j).mul
      (hQ e.open_baseSet (hv.contMDiffOn i) (hv.contMDiffOn j))
  refine (hf.congr ?_).contMDiffAt (e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (fun q : M => TangentSpace A q) p))
  intro q hq
  rw [he hq]
  simpa only [faceTrace,hv.toBasisAt_coe] using
    FaceTrace.matrix_formula (h.faceMetric_frame q).choose_spec (hv.toBasisAt hq) (Q q)

end Curvature.Atoms.NullFace
