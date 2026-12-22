import Curvature.Optical.Massive.Correction.Differentiation.Result
import Curvature.Optical.Massive.Correction.Increment.Solution

/-!
# Differentiating the two corrected paths on an optical face

Proposition `st:a16-massive:correction`, steps 1 and 2. The same
continuous input and solution are used for the interval equations,
the weak derivatives and the almost-everywhere pointwise rate. The
calculation uses chart Lebesgue measure throughout.
-/

open Filter MeasureTheory Set TopologicalSpace Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Sharp (X time slab time_open Cutoff)
open Sobolev (L2Class Hs HasWeakGradient)
open Heat.Parameter (Time)
open Fourier.TimeSlices (WeakTime)
open EnergySpace (clock clock_eq)
open FaceTraces (Encoding V G System L LCost Estimates CovectorData)
open Increment (rates zeta)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {C₀ h η s N b C m B : ℝ} (H : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹) (χ : Cutoff)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (D : Block W)
    {M : ∀ t, Graph.Models D ((H.family hc).slice t) C} {z k : CovectorData s b}
    {S : System (H.family hc) M (Λ D) z} {d : FaceTraces.Data s W m}

local notation "τ" => clock (H.family hc)

theorem Paths.rate
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => zeta H.toSetting (t,x))
    {p : ℝ → FaceTraces.H W} {ξ : ℝ → V W} {w : ℝ → FaceTraces.H (G W)}
    (hp : Paths S d p B ξ w) :
    ∀ᵐ t ∂time s, ∀ g : FaceTraces.H (G W),
      HasWeakGradient ⊤ (Hs.physical zero_le_one (S.solution d (τ t))) g →
      ⇑(w t - L (M (τ t)) (Λ D) (z.z (τ t)) (ξ t)) =ᵐ[volume] fun x =>
        rates H.toSetting D (Hs.physical zero_le_one (S.solution d (τ t)) x) (g x) (t,x) := by
  have ht : ∀ᵐ t ∂time s, t ∈ Ioo 0 s := by rw [time_open]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hp.frozen,ht] with t hd ht'
  have hτ : ∀ᶠ r in 𝓝 t, (τ r).val = r := by
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with r hr
    rw [clock,dif_pos hr]
  exact fun g hg => Increment.operator_derivative H hc D (M := M) (z := z) hz hg hτ hd

variable {ι : Type*} [Fintype ι] {p q : ι → ℕ} {u : ℝ × X → Ambient p q}

include χ in
theorem corrected (hd : D.Clifford) (hC : 0 ≤ C) (hΛ : ‖Λ D‖ ≤ 2)
    (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => zeta H.toSetting (t,x))
    (J : Encoding W p q) (e : EnergySpace.Data (H.family hc) (J.bundle (H.family hc)) u)
    (d : FaceTraces.Data s W m)
    (hp : ∀ t, d.p t = J.read.compLpL 2 volume (e.components.trace t))
    (he : Estimates S k d N) :
    MemLp (inputDerivative J e) 2 (time s) ∧ eLpNorm (inputDerivative J e) 2 (time s) ≤ e.size ∧
    WeakTime 0 s (d.p ∘ τ) (inputDerivative J e) ∧
    ∃ ξ w, Paths S d (inputDerivative J e) (Increment.cost C₀ D * η * N) ξ w := by
  have hI := Increment.solution H hc χ D hz he
  have hη := (H.slices ⟨0,left_mem_Icc.mpr H.time.1.le⟩).size.1
  have hk := Increment.cost_nonneg D H.one
  obtain ⟨hm,hn⟩ := inputDerivative_bound J e
  exact ⟨hm,hn,input_weak d J e hp,solution S d hd hC hΛ hb (by positivity) hI hm
    (input_increment J e d hp)⟩

end Curvature.Optical.Massive.Correction.Differentiation
