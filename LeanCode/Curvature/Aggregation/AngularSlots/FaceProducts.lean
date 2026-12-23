import Curvature.Aggregation.CapInputs.SingleCap

/-!
# Products on a face in the section labels

For `st:fd144-1:derivative-pair`. On a face `{u_ω = v}` the product of a factor in `L^∞_y L²_t`
and a factor in `L²_y L^∞_t` has the `L²(dt dA_t)` norm at most `√K_g` times the product of the two
norms, because the area density in the section labels is at most `K_g`.
-/

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap

namespace LabelChart

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {v : ℝ × Space → ℝ} {K : ℝ} (c : LabelChart D v K)
    {W W' : Type*} [ENorm W] [ENorm W'] {M : ℝ × Space → W} {Z : ℝ × Space → W'}

/-- The product of a factor in `L^∞_y L²_t` and a factor in `L²_y L^∞_t` on a face. -/
theorem face_products (h : Regular D v) (hK : 1 ≤ K) (s : ℝ)
    (hM : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖M p‖ₑ))
    (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖Z p‖ₑ)) :
    eLpNorm (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) 2 (face D v s) ≤
      ENNReal.ofReal √K * (c.faceQ s M * c.faceR s Z) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let μ : Measure ℝ := volume.restrict (Icc 0 S)
  let j (q : ℝ × Plane) : ℝ × (ℝ × Plane) := (q.1,(s,q.2))
  have hj : Measurable j := by fun_prop
  let m (q : ℝ × Plane) : ℝ≥0∞ := ‖M (c.slide (j q))‖ₑ
  let w (q : ℝ × Plane) : ℝ≥0∞ := ‖Z (c.slide (j q))‖ₑ
  let ρ (q : ℝ × Plane) : ℝ≥0∞ := ENNReal.ofReal (c.areaDensity (projIcc 0 S hS.le q.1) (s,q.2))
  have hm : Measurable m := (c.pull_measurable (f := fun p => ‖M p‖ₑ) hM).comp hj
  have hw : Measurable w := (c.pull_measurable (f := fun p => ‖Z p‖ₑ) hZ).comp hj
  have hρ : Measurable ρ := (c.areaDensity_measurable.comp hj).ennreal_ofReal
  have hU (y : Plane) : ∀ᵐ t ∂μ, ρ (t,y) ≤ ENNReal.ofReal K :=
    .of_forall fun t => ENNReal.ofReal_le_ofReal
      (c.areaDensity_bounds hK (projIcc 0 S hS.le t).property (s,y)).2
  have hQ : c.faceQ s M = mixed volume (Icc 0 S) ⊤ 2 m :=
    mixed_congr measurableSet_Icc fun t ht y => by
      change _ = ‖M (c.slide (t,(s,y)))‖ₑ
      rw [c.slide_eq (q := (t,(s,y))) ht]
  have hR : c.faceR s Z ^ 2 = ∫⁻ y, essSup (fun t => w (t,y)) μ ^ 2 := by
    have h1 : c.faceR s Z = mixed volume (Icc 0 S) 2 ⊤ w :=
      mixed_congr measurableSet_Icc fun t ht y => by
        change _ = ‖Z (c.slide (t,(s,y)))‖ₑ
        rw [c.slide_eq (q := (t,(s,y))) ht]
    rw [h1,mixed_top,square_norm]
    rfl
  have hN : ∀ᵐ y : Plane, ∫⁻ t, m (t,y) ^ 2 ∂μ ≤ c.faceQ s M ^ 2 := by
    rw [hQ,mixed,eLpNorm_exponent_top,eLpNormEssSup]
    refine (ENNReal.ae_le_essSup fun y : Plane =>
      ‖eLpNorm (fun t => m (t,y)) 2 μ‖ₑ).mono fun y hy => ?_
    refine Eq.trans_le ?_ (pow_le_pow_left' hy 2)
    rw [enorm_eq_self,square_norm]
    rfl
  have hA : MeasurableSet (Icc 0 S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  let f : ℝ × Space → ℝ≥0∞ := (Icc 0 S ×ˢ univ).indicator fun p => (‖M p‖ₑ * ‖Z p‖ₑ) ^ 2
  have hf : Measurable f := extend_measurable hA ((hM.mul hZ).pow_const 2)
  refine root_le hK0.le ?_
  have h1 : ∫⁻ p, ‖‖M p‖ₑ * ‖Z p‖ₑ‖ₑ ^ 2 ∂face D v s = ∫⁻ p, f p ∂face D v s :=
    lintegral_congr_ae ((face_ae h s).mono fun p hp => by
      change _ = (Icc 0 S ×ˢ univ).indicator (fun p => (‖M p‖ₑ * ‖Z p‖ₑ) ^ 2) p
      rw [indicator_of_mem (show p ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨hp.1,mem_univ _⟩)]
      rfl)
  have h2 : ∫⁻ p, f p ∂face D v s =
      ∫⁻ t, (∫⁻ y : Plane, ρ (t,y) * (m (t,y) * w (t,y)) ^ 2) ∂μ := by
    rw [lintegral_face h hf s]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    refine (c.lintegral_section h ht s (hf.comp measurable_prodMk_left)).trans
      (lintegral_congr fun y => ?_)
    change ENNReal.ofReal (c.areaDensity t (s,y)) * (Icc 0 S ×ˢ univ).indicator
      (fun p => (‖M p‖ₑ * ‖Z p‖ₑ) ^ 2) (t,c.x t (s,y)) =
        ENNReal.ofReal (c.areaDensity (projIcc 0 S hS.le t) (s,y)) *
          (‖M (c.slide (t,(s,y)))‖ₑ * ‖Z (c.slide (t,(s,y)))‖ₑ) ^ 2
    rw [indicator_of_mem (show (t,c.x t (s,y)) ∈ Icc 0 S ×ˢ (univ : Set Space) from
      ⟨ht,mem_univ _⟩),projIcc_of_mem hS.le ht,c.slide_eq (q := (t,(s,y))) ht]
    rfl
  rw [square_norm,h1,h2,lintegral_lintegral_swap (hρ.mul ((hm.mul hw).pow_const 2)).aemeasurable,
    mul_pow,hR,← mul_assoc]
  exact product_sup hU hm hw hN

end LabelChart

namespace ChartedSlab

variable {S Kg : ℝ} (G : ChartedSlab S Kg)

/-- The product of a factor in `L^∞_y L²_t` and a factor in `L²_y L^∞_t` on every face. -/
theorem face_products {W W' : Type*} [ENorm W] [ENorm W'] {M : Event → W} {Z : Event → W'}
    (hM : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖M p‖ₑ))
    (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖Z p‖ₑ)) (v : ℝ) (θ : Sphere) :
    eLpNorm (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) 2 (G.face v θ) ≤ ENNReal.ofReal √Kg *
      ((G.charts.chart θ).faceQ v M * (G.charts.chart θ).faceR v Z) := by
  rw [← G.face_eq v θ]
  exact (G.charts.chart θ).face_products (G.family.regular θ) G.one_le v hM hZ

end ChartedSlab

end Curvature.Aggregation.CapInputs
