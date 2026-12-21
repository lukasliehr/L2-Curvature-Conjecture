import Curvature.Registration.Crossing.Lower
import Curvature.Registration.Crossing.Compare

/-!
# Identification on the lower layer

Proposition 32.10, Step 4. Transport the cap jet along the original
normal flow. This gives equality of the two maps at every point of
an open set. Only then identify the derivatives throughout that set.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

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
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace Crossing

open Metric

variable {b R₀ Cb C Γ δ w : ℝ} {e : OpenPartialHomeomorph M Model}
    {ψ : Model → M} {ψb : X → M} {W V : Set M} {D : Gauge.Map}
    {d : Setting h c R} {f : Registered d}


variable (Hc : CommonInverse I t f.Y d.U₁ b T (radius R₀ Cb T) ψ ψb W e)
    (hr : Radius R₀ Cb b T)
    (hcap : ∀ x ∈ closedBall (0:X) (radius R₀ Cb T b),
      ClosedData I g t f.Y f.L R.G R.ν d.U₁ d.Q₁ Γ C (ψb x))

include Hc hr hcap

theorem lower_identification (hD : Gauge.Comparison (O e) b (radius R₀ Cb T b)
    (g₁ I g e) (g₂ f.Y R.G e) Cb D δ)
    (hwb : w < b) (hwd : w ≤ δ) {C' : ℝ} (hC : C' < Cb)
    (hbox : ∀ z : Model, z.1 ∈ Icc (b-w) b → ‖z.2‖ < radius R₀ Cb T z.1 →
      z ∈ e.target ∧ e.symm z ∈ V)
    (hs : V ⊆ Zdomain e D)
    (hv : ∀ p ∈ V, tilt I g t (Z t f.Y e D) R.G R.ν p ∈ Ioo 0 5 ∧
      ‖mvfderiv I (spatial f.Y) p (normalVelocity I g t p)‖ < C')
    (z : Model) (hz : z.1 ∈ Ioo (b-w) b) (hx : ‖z.2‖ < radius R₀ Cb T z.1) :
    f.Y (e.symm z) = Z t f.Y e D (e.symm z) := by
  obtain ⟨x,he,hx'⟩ := lower_line Hc hr hwb hC hbox (fun p hp => (hv p hp).2) z hz hx
  have ht := hx' b (right_mem_Icc.mpr hz.2.le)
  let y := spatial f.Y (F (b,x))
  have hy : y ∈ closedBall 0 (radius R₀ Cb T b) := mem_closedBall_zero_iff.mpr ht.1.le
  have htop : F (b,x) = ψb y := ht.2.1.symm.trans (Hc.cap _ hy).2
  obtain ⟨_,hY,hL⟩ := Z_cap Hc hD hy
  have hl := hL.trans (hcap _ hy).linear.symm
  rw [← htop] at hY hl
  have hJ : Icc z.1 b ⊆ J.carrier := by
    rw [h.interval]
    exact Icc_subset_Icc ((sub_pos.mpr hwb).trans hz.1).le hr.lower.2.le
  have hh := Identification.identify_pair (x := x) h d.smooth R.isMetricOn d.subV d.B_eq
    f.choice.A_smooth d.B_smooth f.choice.A_bound d.B_bound (d.fix f.choice) hz.2 hJ
    (f.solution.segment x _ _ hz.2 hJ)
    (fun r hr' => Z_germ_on Hc hD (hs (hx' r hr').2.2))
    (fun r hr' => by
      have hp := hx' r (Ioo_subset_Icc_self hr')
      have hc := lower_cone (δ := δ) (b := b) (R₀ := R₀) (Cb := Cb) (T := T)
        (z := (r,spatial f.Y (F (r,x)))) ⟨by dsimp; linarith [hz.1,hr'.1],hr'.2.le⟩ hp.1
      have hi := Z_isometry Hc hD h.space.slab.metric.toSmoothMetric R.isMetricOn d.subV hc hr'.2
      rwa [hp.2.1] at hi)
    (fun r hr' => (neg_pos.mp (hv _ (hx' r (Ioo_subset_Icc_self hr')).2.2).1.1).le)
    (fun r hr' => (hv _ (hx' r (Ioo_subset_Icc_self hr')).2.2).1.2.le)
    hY hl z.1 (left_mem_Icc.mpr hz.2.le)
  rw [he] at hh
  exact hh.1.symm

theorem lower_registration (hb : 0 < b) (hΓ : Γ ≤ 4) (hC : 0 < C) (hCD : C < Cb)
    {η : Model → ℝ} (hg : Graph I g t f.Y R.G R.ν d.U₁ b T (radius R₀ Cb T) ψ η) :
    ∃ w : ℝ, 0 < w ∧ ∀ z : Model, z.1 ∈ Ioo (b-w) b → ‖z.2‖ < radius R₀ Cb T z.1 →
      R1At I g t f.Y R.G R.ν d.U₁ (e.symm z) := by
  obtain ⟨D,δ,hD⟩ := compare h Hc d.vacuum R.isMetricOn d.subV R.vacuum d.axis
    f.solution.smooth hr.continuous hr.increasing hr.positive hC hCD
    (fun _ hz => (hg.atPoint hz).metric) hcap
  obtain ⟨C',_,hc,V,ho,hk,hs,hv⟩ := margins h Hc hD f.solution.smooth R.G_smooth.continuousOn
    d.subV (R.ν_smooth.continuousOn.mono d.subV) hΓ hCD hcap
  obtain ⟨w,hw,hwb,hwd,hbox⟩ := lower_width Hc hr hb hD.positive ho hk
  let U := {z : Model | z.1 ∈ Ioo (b-w) b ∧ ‖z.2‖ < radius R₀ Cb T z.1}
  have hu : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm (hr.continuous.comp continuous_fst))
  have hsub : U ⊆ e.target := fun z hz => (hbox z (Ioo_subset_Icc_self hz.1) hz.2).1
  have hop := e.symm.isOpen_image_of_subset_source hu hsub
  have he : EqOn f.Y (Z t f.Y e D) (e.symm '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact lower_identification Hc hr hcap hD hwb hwd hc hbox hs hv z hz.1 hz.2
  have hm : R1 I g t (Z t f.Y e D) R.G R.ν d.U₁ (e.symm '' U) := by
    refine ⟨hop,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have hc' := lower_cone (z := z) (δ := δ) (b := b) (R₀ := R₀) (Cb := Cb) (T := T)
      ⟨(sub_le_sub_left hwd b).trans_lt hz.1.1,hz.1.2.le⟩ hz.2
    have hmem := (Z_image Hc hD (hD.domain hc')).1
    exact h.r1_of_tilt hmem
      (Z_metric Hc hD h.space.slab.metric.toSmoothMetric R.isMetricOn d.subV hc')
      (R.ν_unit _ (d.subV hmem)) (hv _ (hbox z (Ioo_subset_Icc_self hz.1) hz.2).2).1.1
  exact ⟨w,hw,fun z hz hx => (hm.congr hop (Subset.refl _) he).atPoint _ ⟨z,⟨hz,hx⟩,rfl⟩⟩

end Crossing
end Curvature.Registration
