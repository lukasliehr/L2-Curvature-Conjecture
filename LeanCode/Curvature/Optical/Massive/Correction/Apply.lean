import Curvature.Optical.Massive.Correction.Target
import Curvature.Optical.Massive.Correction.Energy
import Curvature.Optical.Massive.Correction.Mixed

/-!
# Resolving the corrected path on an actual face

Combine the weak derivative on the fixed graph, the energy in the
bundle with its additional covector slot, and the mixed error.
The final identity applies to the time derivatives of these very
energy records. Only the undifferentiated input size enters the bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000
open scoped Manifold
open FaceTraces (Encoding G H V System Estimates CovectorData)
open Graph (Models)
open Differentiation (inputDerivative inputDerivative_ae)
open EnergySpace (clock)
open EnergyProduct (restrict)

universe u v
variable {E : Type u} {Y : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {s C₀ h η m C b A L K : ℝ} {χ : Cutoff}
    {W Z : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {ι : Type} [Fintype ι] {p q : ι → ℕ}
    {D : Block W} (J : Encoding W p q) {I : W →ₗᵢ[ℝ] Z}
    {f : ℝ × X → Ambient p q} {R : Bulk s W →L[ℂ] Bulk s (G W)}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1300000

variable (F : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹)
    {M : ∀ t, Models D ((F.family hc).slice t) C}
    {N : ∀ t, Models D ((F.family hc).slice t) K}
    {z k : CovectorData s b} (S : System (F.family hc) M (Λ D) z)

theorem apply_face (hd : D.Clifford) (hC : 0 ≤ C) (hΛ : ‖Λ D‖ ≤ 2)
    (hb : 0 ≤ b) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => Increment.zeta F.toSetting (t,x))
    (hk : ∀ t, ⇑(FaceTraces.value (k.z t)) =ᵐ[volume] fun x => Bilinear.kappa F.toSetting (t,x))
    (hR : Besov.Conclusion χ (F.family hc) N L I R)
    (e : EnergySpace.Data (F.family hc) (J.bundle (F.family hc)) f)
    (d : FaceTraces.Data s W m)
    (he : ∀ t, d.p t = J.read.compLpL 2 volume (e.components.trace t))
    (hE : Estimates S k d (A*e.size.toReal)) :
    Solved J χ R e (outputCost C₀ C b A L D p q) := by
  have hm := ENNReal.toReal_nonneg (a := e.size)
  have heq : e.size = ENNReal.ofReal e.size.toReal := (ENNReal.ofReal_toReal e.finite.ne).symm
  have hi := Increment.cost_nonneg D F.one
  have ht := (F.slices ⟨0,left_mem_Icc.mpr F.time.1.le⟩).size.2
  obtain ⟨hp,hp',_,ξ,w,Hw⟩ := Differentiation.corrected F hc χ D hd hC hΛ hb
    (mul_nonneg ha hm) hz J e d he hE
  have hξ : eLpNorm ξ 2 (time s) ≤ ENNReal.ofReal (4 * scale A (Increment.cost C₀ D) * e.size.toReal) :=
    (derivative_size ha hi hm ht (hp'.trans_eq heq) Hw.bound).trans_eq (by rw [abs_of_pos (by norm_num : (0:ℝ) < 4)])
  have ht' := scale_pos ha hi
  obtain ⟨v,hv,hv',hv''⟩ := mixed F hc χ D S d hE hz hk Hw hξ
    (mul_nonneg ha hm) (by positivity)
  obtain ⟨y,out,_,hout,hn,hae⟩ := Energy.result J S d χ (e := e) hd hE he Hw
  have hμ := FaceTraces.Inputs.measure s
  obtain ⟨P,U,err,hP,hU,hr,herr⟩ := finish hd hR M (ξ ∘ Subtype.val)
    (hp.comp_measurePreserving hμ) (Hw.gradientMem.comp_measurePreserving hμ) hv hv'' hae
  refine ⟨y,out,P,U,err,?_,?_,hr,?_⟩
  · filter_upwards [hP,hμ.quasiMeasurePreserving.ae (inputDerivative_ae J e)] with t h₁ h₂
    rw [h₁]
    exact h₂
  · filter_upwards [hU,hout] with t h₁ h₂
    rw [h₁]
    exact h₂.symm
  have hw := derivative_size ha hi hm ht heq.le (le_refl
    (ENNReal.ofReal (4 * FaceTraces.LCost C b + 1) *
      (e.size + ENNReal.ofReal (2*(Increment.cost C₀ D * η * (A * e.size.toReal))))))
  exact (combine ha hi (Bilinear.applyCost_nonneg D F.one) (Energy.cost_pos _ _ _).le
    hl hm ht hw hn hv' herr).trans_eq (by
      rw [ENNReal.ofReal_mul' hm,ENNReal.ofReal_toReal e.finite.ne]; rfl)

end Curvature.Optical.Massive.Correction
