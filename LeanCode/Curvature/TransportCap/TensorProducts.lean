import Curvature.TransportCap.Scalars

/-!
# Products of tensor fields in transported coordinates

Lemma `st:fd139-1:ray-product` for Borel spatial tensors with their lengths in all norms, and its
application to the charts of a transport slab. Null sets of the volume are null on almost every
ray, since the density in the labels is positive, and the norm `L²_z L¹_t` is subadditive.
-/

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Tensor (ComplexTensor)

namespace RayChart

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {v : ℝ × Space → ℝ} {K : ℝ} (c : RayChart D v K)

/-- The products in transported coordinates for the lengths of two Borel spatial tensors. -/
theorem tensor_products {r s r' s' : ℕ} (h : Regular D v) (hK : 1 ≤ K)
    (hn : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → D.n p ∈ Icc (1/2 : ℝ) 1)
    (hb : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → lapse D v p ∈ Icc (1/2 : ℝ) (5/4))
    {M : ℝ × Space → ComplexTensor Space r s} {Z : ℝ × Space → ComplexTensor Space r' s'}
    (hM : BorelTensor (Time.Domain.closedInterval hS) (univ : Set Unit) fun p _ => M p)
    (hZ : BorelTensor (Time.Domain.closedInterval hS) (univ : Set Unit) fun p _ => Z p) :
    eLpNorm (fun p => tensorLength D p (Z p)) 2 (slabVolume D) ≤
      ENNReal.ofReal √(2 * K * S) * c.R (fun p => tensorLength D p (Z p)) ∧
    eLpNorm (fun p => tensorLength D p (M p) * tensorLength D p (Z p)) 2 (slabVolume D) ≤
      ENNReal.ofReal √(2 * K) *
        (c.Q (fun p => tensorLength D p (M p)) * c.R (fun p => tensorLength D p (Z p))) ∧
    c.one (fun p => tensorLength D p (M p) * tensorLength D p (Z p)) ≤
      ENNReal.ofReal √(4 * K) * (c.Q (fun p => tensorLength D p (M p)) *
        eLpNorm (fun p => tensorLength D p (Z p)) 2 (slabVolume D)) := by
  obtain ⟨h1,h2,h3⟩ := c.products (M := fun p => tensorLength D p (M p))
    (Z := fun p => tensorLength D p (Z p)) h hK hn hb (hM.length_at D (mem_univ ())).enorm
    (hZ.length_at D (mem_univ ())).enorm
  have he (p : ℝ × Space) : ‖tensorLength D p (M p) * tensorLength D p (Z p)‖ₑ =
      ‖‖tensorLength D p (M p)‖ₑ * ‖tensorLength D p (Z p)‖ₑ‖ₑ := by rw [enorm_mul,enorm_eq_self]
  exact ⟨h1,(eLpNorm_congr_enorm_ae (.of_forall he)).trans_le h2,
    (c.one_mono fun p => (he p).le).trans h3⟩

/-- Statements which hold almost everywhere for the volume hold on almost every ray. -/
theorem ae_ray (h : Regular D v) (hK : 1 ≤ K)
    (hn : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → D.n p ∈ Icc (1/2 : ℝ) 1)
    (hb : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → lapse D v p ∈ Icc (1/2 : ℝ) (5/4))
    {P : ℝ × Space → Prop} (hP : ∀ᵐ p ∂slabVolume D, P p) :
    ∀ᵐ z : ℝ × Plane, ∀ᵐ t ∂volume.restrict (Icc 0 S), P (c.point (t,z)) := by
  obtain ⟨N,hN,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let f : ℝ × Space → ℝ≥0∞ := N.indicator 1
  have hf : Measurable f := measurable_one.indicator hm
  let g (q : ℝ × (ℝ × Plane)) : ℝ≥0∞ :=
    ENNReal.ofReal (c.density (projIcc 0 S hS.le q.1,q.2)) * f (c.slide q)
  have hg : Measurable g := (c.density_measurable h).ennreal_ofReal.mul (hf.comp c.slide_measurable)
  have he {t : ℝ} (ht : t ∈ Icc 0 S) (z : ℝ × Plane) :
      g (t,z) = ENNReal.ofReal (c.density (t,z)) * f (c.point (t,z)) := by
    change ENNReal.ofReal (c.density (projIcc 0 S hS.le t,z)) * f (c.slide (t,z)) = _
    rw [c.slide_eq (q := (t,z)) ht,projIcc_of_mem hS.le ht]
  have h1 : ∫⁻ z : ℝ × Plane, ∫⁻ t in Icc 0 S, g (t,z) = 0 := by
    have h2 := c.lintegral_volume h hf
    rw [lintegral_indicator_one hm,h0] at h2
    refine Eq.trans (lintegral_congr fun z => ?_) h2.symm
    exact setLIntegral_congr_fun measurableSet_Icc fun t ht => he ht z
  have h2 : Measurable fun z : ℝ × Plane => ∫⁻ t in Icc 0 S, g (t,z) := hg.lintegral_prod_left'
  filter_upwards [(lintegral_eq_zero_iff h2).mp h1] with z hz
  have h3 : Measurable fun t => g (t,z) := hg.comp measurable_prodMk_right
  filter_upwards [(lintegral_eq_zero_iff h3).mp hz,ae_restrict_mem measurableSet_Icc] with t ht hs
  have h4 : ENNReal.ofReal (c.density (t,z)) * f (c.point (t,z)) = 0 := (he hs z).symm.trans ht
  have h5 : 0 < c.density (t,z) := lt_of_lt_of_le (by positivity)
    (c.density_bounds hK (q := (t,z)) hs (hn _ hs) (hb _ hs)).1
  have h6 := (mul_eq_zero.mp h4).resolve_left (ENNReal.ofReal_pos.mpr h5).ne'
  by_contra hc
  have h7 : c.point (t,z) ∈ N := hN hc
  rw [show f (c.point (t,z)) = 1 from indicator_of_mem h7 1] at h6
  exact one_ne_zero h6

/-- The norm `L²_z L¹_t` is subadditive on Borel lengths. -/
theorem one_add {f g : ℝ × Space → ℝ≥0∞} (hf : Measurable ((Icc 0 S ×ˢ univ).restrict f))
    (hg : Measurable ((Icc 0 S ×ˢ univ).restrict g)) :
    c.one (fun p => f p + g p) ≤ c.one f + c.one g := by
  let A (f : ℝ × Space → ℝ≥0∞) (z : ℝ × Plane) : ℝ≥0∞ := ∫⁻ t in Icc 0 S, f (c.slide (t,z))
  have hA {f : ℝ × Space → ℝ≥0∞} (hf : Measurable ((Icc 0 S ×ˢ univ).restrict f)) :
      Measurable (A f) := (c.pull_measurable hf).lintegral_prod_left'
  have he (f : ℝ × Space → ℝ≥0∞) : c.one f = eLpNorm (A f) 2 volume := by
    rw [SliceChart.one,mixed]
    refine eLpNorm_congr_enorm_ae (.of_forall fun z => ?_)
    rw [enorm_eq_self,eLpNorm_one_eq_lintegral_enorm,enorm_eq_self]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [c.slide_eq (q := (t,z)) ht,enorm_eq_self]
  have hs : A (fun p => f p + g p) = A f + A g :=
    funext fun z => lintegral_add_left ((c.pull_measurable hf).comp measurable_prodMk_right) _
  rw [he,he,he,hs]
  exact eLpNorm_add_le (hA hf).aestronglyMeasurable (hA hg).aestronglyMeasurable one_le_two

/-- The norm `L²_z L¹_t` is monotone almost everywhere on almost every ray. -/
theorem one_ae {W W' : Type*} [ENorm W] [ENorm W'] {H : ℝ × Space → W} {H' : ℝ × Space → W'}
    (h : ∀ᵐ z : ℝ × Plane, ∀ᵐ t ∂volume.restrict (Icc 0 S),
      ‖H (c.point (t,z))‖ₑ ≤ ‖H' (c.point (t,z))‖ₑ) : c.one H ≤ c.one H' :=
  eLpNorm_mono_enorm_ae (h.mono fun z hz => by
    rw [enorm_eq_self,enorm_eq_self]
    exact eLpNorm_mono_enorm_ae hz)

end RayChart

namespace Transport

variable {S K : ℝ} (G : Transport S K)

/-- The products in the chart of an angle of a transport slab. -/
theorem products (θ : Sphere) {W W' : Type*} [ENorm W] [ENorm W'] {M : ℝ × Space → W}
    {Z : ℝ × Space → W'} (hM : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖M p‖ₑ))
    (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖Z p‖ₑ)) :
    eLpNorm Z 2 G.V ≤ ENNReal.ofReal √(2 * K * S) * (G.chart θ).R Z ∧
    eLpNorm (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) 2 G.V ≤
      ENNReal.ofReal √(2 * K) * ((G.chart θ).Q M * (G.chart θ).R Z) ∧
    (G.chart θ).one (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) ≤
      ENNReal.ofReal √(4 * K) * ((G.chart θ).Q M * eLpNorm Z 2 G.V) :=
  (G.chart θ).products (G.regular θ) G.one_le G.n_mem (fun p hp => (G.lapse_eq hp θ).symm ▸
    G.b_mem p hp θ) hM hZ

theorem ae_ray (θ : Sphere) {P : ℝ × Space → Prop} (hP : ∀ᵐ p ∂G.V, P p) :
    ∀ᵐ z : ℝ × Plane, ∀ᵐ t ∂volume.restrict (Icc 0 S), P ((G.chart θ).point (t,z)) :=
  (G.chart θ).ae_ray (G.regular θ) G.one_le G.n_mem (fun p hp => (G.lapse_eq hp θ).symm ▸
    G.b_mem p hp θ) hP

end Transport

end Curvature.TransportCap
