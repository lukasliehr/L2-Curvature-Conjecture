import Curvature.Registration.SmallGraph.Acceleration.Normal

/-!
# Transport along the real clock

The metric identity on a relative open neighbourhood gives the
Christoffel transformation in an extended ambient chart. Differentiating
the linear map on the moving normal cancels the source Christoffel term.
Within derivatives in this chart apply at the two faces as well.

See `st:fe001-1:graphs`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf)
open Scalar (Target)
open Identification (chart_deriv chart_value)
open NormalLapse.Product (normalCurve normalRate)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)
    {Y : M → Target} {G : Target → Chart.Form Target} {V U₁ : Set Target}
    {ν : Target → Target} {W : Set M} {x : N} {U : Set ℝ} {r : ℝ}

include hs

theorem pushed_derivative (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)
    (he : HasChartExtensions I D₄ Y) (hR : R1 I g t Y G ν U₁ W)
    (hr : r ∈ J.carrier) (hp : F (r,x) ∈ W) :
    let p := F (r,x)
    let n := lapse I g t p
    let Z := pushedNormal I g t Y p
    HasDerivWithinAt (fun s => pushedNormal I g t Y (F (s,x)))
      (n • mvfderiv I Y p (acceleration h p) - n • Chart.christoffel G (Y p) Z Z) J.carrier r := by
  intro p n Z
  let z := extChartAt I p p
  let v := chartD I p p (normalVelocity I g t p)
  let w := chartD I p p (normal I g t p)
  have ha := mem_extChartAt_source (I := I) p
  have hd := h.param.velocity _ hr x p ha
  obtain ⟨K,D,hK⟩ := h.space.slab.metric.toSmoothMetric.local_extension p p ha
  obtain ⟨φ,O,hφ⟩ := Identification.smoothAt_of_extensions he p
  have hD := (hφ.smooth.fderiv_of_isOpen hφ.isOpen (m := ∞) (by simp)).contDiffAt
    (hφ.isOpen.mem_nhds hφ.mem)
  have hh : HasDerivWithinAt (fun s => fderiv ℝ φ (extChartAt I p (F (s,x))))
      (fderiv ℝ (fderiv ℝ φ) z v) J.carrier r :=
    (hD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt r hd
  have hn := normal_coordinate_rate h hs hr hK
  have hm := hh.clm_apply hn
  have heq : (fun s => pushedNormal I g t Y (F (s,x))) =ᶠ[𝓝[J.carrier] r]
      fun s => fderiv ℝ φ (extChartAt I p (F (s,x))) (normalCurve I g t F p x s) := by
    filter_upwards [(h.param.curve_continuous x _ hr).eventually (extChartAt_source_mem_nhds' ha),
      hd.continuousWithinAt.eventually (hφ.isOpen.mem_nhds hφ.mem)] with s h₁ h₂
    exact (chart_deriv hφ h₁ h₂ _).symm
  have hi : Identification.IsometryAt I g G U₁ Y p :=
    ⟨(hR.atPoint p hp).mem,(hR.openSet.eventually_mem hp).mono fun q hq => (hR.atPoint q hq).metric⟩
  have hdim : finrank ℝ E = finrank ℝ Target := by
    rw [h.space.slab.dimension]
    simp [Target,Einstein.X]
  have htr := Identification.map_interior hG hV (B := Chart.christoffel G)
    (fun _ _ => rfl) hdim hφ hK ha hφ.mem hK.mem hi v w
  have hv : fderiv ℝ φ z v = n • Z := by
    unfold z v
    rw [chart_deriv hφ ha hφ.mem,normalVelocity,map_smul]
    rfl
  have hw : fderiv ℝ φ z w = Z := chart_deriv hφ ha hφ.mem _
  have hz : φ z = Y p := chart_value hφ ha hφ.mem
  change fderiv ℝ φ z (Chart.christoffel K z v w) =
    fderiv ℝ (fderiv ℝ φ) z v w + Chart.christoffel G (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) at htr
  rw [hv,hw,hz,map_smul,smul_apply] at htr
  have hl : fderiv ℝ φ z (chartD I p p (n • acceleration h p)) =
      n • mvfderiv I Y p (acceleration h p) := by
    unfold z
    rw [chart_deriv hφ ha hφ.mem,map_smul]
  convert hm.congr_of_eventuallyEq_of_mem heq hr using 1 <;> try rfl
  change _ = fderiv ℝ (fderiv ℝ φ) z v w +
    fderiv ℝ φ z (chartD I p p (n • acceleration h p) - Chart.christoffel K z v w)
  rw [map_sub,hl,htr]
  abel

theorem line_derivatives (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)
    (he : HasChartExtensions I D₄ Y) (hR : R1 I g t Y G ν U₁ W)
    (hsub : U ⊆ J.carrier) (hr : r ∈ U) (hp : F (r,x) ∈ W) :
    let p := F (r,x)
    let n := lapse I g t p
    let Z := pushedNormal I g t Y p
    let A := mvfderiv I Y p (acceleration h p)
    HasDerivWithinAt (fun s => Y (F (s,x))) (n • Z) U r ∧
    HasDerivWithinAt (fun s => pushedNormal I g t Y (F (s,x)))
      (n • A - n • Chart.christoffel G (Y p) Z Z) U r ∧
    G (Y p) Z Z = -1 ∧ G (Y p) Z A = 0 ∧ G (Y p) A A = g p (acceleration h p) (acceleration h p) := by
  refine ⟨?_,(pushed_derivative h hs hG hV he hR (hsub hr) hp).mono hsub,
    acceleration_transport h hs (hR.atPoint _ hp)⟩
  have hsub' : U ⊆ Icc 0 T := hsub.trans h.interval.le
  have hd := Identification.image_derivative h h.interval.ge (hsub' hr)
    (Identification.smoothAt_of_extensions he (F (r,x)))
  rw [normalVelocity,map_smul] at hd
  exact hd.mono hsub'

end Curvature.Registration.SmallGraph
