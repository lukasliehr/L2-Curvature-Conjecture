import Curvature.Registration.Crossing.Compare.Signature
import Curvature.Registration.Crossing.Metrics.Basic

/-!
# The clock and spatial derivatives of the common inverse

For `sc:registration:crossing-cap`, differentiate the inverse identity
on the open coordinate image. The time and spatial projections give
the corresponding tests for the physical pullback at every cap point.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)
open Einstein (spacetime spacePart)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {V : Set Einstein.X}

namespace Crossing

local notation "A" => 𝓘(ℝ,Model)
variable {b T Cb : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : Einstein.X}

section Coordinates

variable (Hc : CommonInverse I t Y U₁ b T R ψ ψb W e)

include Hc

theorem coordinates_Jm_deriv (hy : y ∈ O e) (u : Einstein.X) :
    mfderiv I A (coordinates t Y) (Jm e y) (mfderiv B I (Jm e) y u) = spacetime.symm u := by
  have hc := (Hc.forward.contMDiffAt (e.open_source.mem_nhds (Jm_mem hy))).mdifferentiableAt
    (by simp)
  have hj := ((Jm_smooth Hc).contMDiffAt ((open_O e).mem_nhds hy)).mdifferentiableAt (by simp)
  have he : coordinates t Y ∘ Jm e =ᶠ[𝓝 y] spacetime.symm :=
    ((open_O e).eventually_mem hy).mono fun _ hz => Hc.right hz
  have hd := he.mfderiv_eq (I := B) (I' := A)
  rw [mfderiv_comp _ hc hj,mfderiv_eq_fderiv,spacetime.symm.hasFDerivAt.fderiv] at hd
  exact DFunLike.congr_fun hd u

theorem Jm_cap (hy : y ∈ Gauge.cap b (R b)) : Jm e y = ψb (spacePart y) := by
  have hh : spacePart y ∈ Metric.closedBall (0:X) (R b) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hy.2
  rw [Jm,Function.comp_apply,Einstein.spacetime_symm,hy.1,(Hc.cap _ hh).2]

end Coordinates

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {t₀ : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F t₀ T γ)
    (Hc : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hY : ContMDiff I B ∞ Y) (haxis : FutureAxis G N₀ U₁)
    (hcap : ∀ x ∈ Metric.closedBall (0:X) (R b), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψb x))

include h Hc hY

theorem Jm_derivatives (hy : y ∈ O e) (u : Einstein.X) :
    mvfderiv I t (Jm e y) (mfderiv B I (Jm e) y u) = u 0 ∧
    mvfderiv I (spatial Y) (Jm e y) (mfderiv B I (Jm e) y u) = spacePart u := by
  have he := (coordinates_deriv h.space.slab.clock hY (Jm e y)
    (mfderiv B I (Jm e) y u)).symm.trans (coordinates_Jm_deriv Hc hy u)
  rw [spatial_deriv hY]
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

omit h hY [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] in
include hcap in
theorem cap_data (hy : y ∈ Gauge.cap b (R b)) :
    ClosedData I g t Y L G N₀ U₁ Q Γ C (Jm e y) := by
  rw [Jm_cap Hc hy]
  exact hcap _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.2)

include haxis in
theorem cap_time (ha : ∀ y ∈ Gauge.cap b (R b), R1At I g t Y G N₀ U₁ (Jm e y))
    (y : Einstein.X) (hy : y ∈ Gauge.cap b (R b)) :
    (g₁ I g e y).val 0 0 < 0 := by
  have hd := Jm_derivatives h Hc hY (Hc.cap_image hy)
  exact time_test hY haxis (ha y hy) (metric₁ h.space.slab.metric.toSmoothMetric e y)
    (fun u => (hd u).1) (fun u => (hd u).2)

theorem cap_space (y : Einstein.X) (hy : y ∈ Gauge.cap b (R b)) :
    (Einstein.spatial (g₁ I g e y).val).PosDef := by
  have hd := Jm_derivatives h Hc hY (Hc.cap_image hy)
  exact space_test h (metric₁ h.space.slab.metric.toSmoothMetric e y)
    (fun u => (hd u).1) (fun u => (hd u).2)

include hcap in
theorem cap_speed : Gauge.Speed (g₁ I g e) b (R b) C := by
  intro y hy
  have hd := Jm_derivatives h Hc hY (Hc.cap_image hy)
  exact speed_test h (cap_data Hc hcap hy) (metric₁ h.space.slab.metric.toSmoothMetric e y)
    (fun u => (hd u).1) (fun u => (hd u).2)

theorem physical_datum (hd : MetricData (O e) (g₁ I g e))
    (ha : ∀ y ∈ Gauge.cap b (R b), R1At I g t Y G N₀ U₁ (Jm e y))
    (haxis : FutureAxis G N₀ U₁) : Gauge.Datum (O e) b (R b) (g₁ I g e) := by
  exact ⟨open_O e,Hc.cap_image,hd.smooth,hd.units,fun y hy _ => hd.vacuum y hy,
    cap_time h Hc hY haxis ha,cap_space h Hc hY⟩

omit h hY in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] in
theorem reference_datum (hd : MetricData (O e) (g₂ Y G e))
    (he : EqOn (g₁ I g e) (g₂ Y G e) (Gauge.cap b (R b)))
    (hp : Gauge.Datum (O e) b (R b) (g₁ I g e)) : Gauge.Datum (O e) b (R b) (g₂ Y G e) := by
  refine ⟨open_O e,Hc.cap_image,hd.smooth,hd.units,fun y hy _ => hd.vacuum y hy,?_,?_⟩
  · intro y hy
    rw [← he hy]
    exact hp.time y hy
  · intro y hy
    rw [← he hy]
    exact hp.space y hy

include haxis hcap in
theorem compare_of_metrics (hr : 0 < R b) (hC : 0 < C) (hCD : C < Cb)
    (hd : MetricData (O e) (g₁ I g e)) (hd' : MetricData (O e) (g₂ Y G e))
    (he : EqOn (g₁ I g e) (g₂ Y G e) (Gauge.cap b (R b)))
    (hj : EqOn (Einstein.jet (g₁ I g e)) (Einstein.jet (g₂ Y G e)) (Gauge.cap b (R b))) :
    ∃ (D : Gauge.Map) (δ : ℝ), Gauge.Comparison (O e) b (R b) (g₁ I g e) (g₂ Y G e) Cb D δ := by
  have hp := physical_datum h Hc hY hd (fun _ hy => (cap_data Hc hcap hy).r1) haxis
  exact gauge_uniqueness hr hC hCD hp (reference_datum Hc hd' he hp) he hj (cap_speed h Hc hY hcap)

end Crossing
end Curvature.Registration
