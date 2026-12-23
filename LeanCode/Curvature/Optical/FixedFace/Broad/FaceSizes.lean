import Curvature.Optical.AngularGeometry.CurvatureSmooth
import Curvature.Optical.FixedFace.Broad.FaceFields
import Curvature.Optical.FixedFace.Broad.PointBounds
import Curvature.Optical.FixedFace.CurvatureSize
import Curvature.Optical.FixedFace.Ordinary.Orientation

/-!
# Sizes of the increasing phase on a face

For `st:fd114-1:face` and `st:first-angular:broad-transfer:main`. The induced norms of the first
order fields of the increasing phase and of their projected derivatives are the lengths of the
energy fields of the face. The sizes of its null curvature components are the curvature sizes of
the face. The component σ is the same in both up to the sign of the screen pair.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere ChartPlane)
open Bel (ChartPoint ChartSpace)
open Bel.Null (Index axis)
open Chart (Form)
open Cylinder (Base domain)
open NormalizedPhase.Interval (dι)
open Projection

section Screen

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {r : ℕ}
    {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} {θ : A}

/-- A screen field at a fixed angle. -/
theorem screen_tensor (h : P.ScreenField T) (hθ : θ ∈ O) :
    P.ScreenTensor θ (fun p => T p θ) where
  smooth := (h.smooth.comp (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)
  screen p hp := h.screen p hp θ hθ

/-- The component σ up to sign in an arbitrary orthonormal screen pair. -/
theorem sigma_size {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hv : D.Vacuum) (o : D.Oriented)
    {f : Index → ℝ × E} (hf : P.ScreenPair p θ f) :
    |(1/2) * D.four p (f 0) (f 1) (P.B p θ) (P.L p θ)| = |P.sigma o p θ| := by
  obtain ⟨b,hb⟩ := PositivePhase.exists_frame (P := P) hp hθ (o.fibre p)
  have he := hb.screenPair hp hθ
  have hs (a c : Index) : D.metric p (D.Rop p (axis b a) (axis b c) (P.L p θ)) (P.B p θ) =
      2 * Bel.Null.J a c * P.sigma o p θ := by
    have h := PositivePhase.sigma_pair hp hθ hv o (he.fix hp hθ a) (he.fix hp hθ c)
    rwa [show D.volume o p ![D.T p,P.N p θ,axis b a,axis b c] = _ from
      hb.volume_axis hp hθ a c] at h
  let m (i a : Index) : ℝ := D.metric p (f i) (axis b a)
  have hx (i : Index) : f i = m i 0 • axis b 0 + m i 1 • axis b 1 :=
    (he.expand hp hθ (hf.fix hp hθ i)).trans (Fin.sum_univ_two _)
  have ho (i j : Index) : m i 0 * m j 0 + m i 1 * m j 1 = if i = j then 1 else 0 := by
    rw [← hf.pair i j]
    conv_rhs => rw [hx j]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have h₀ := ho 0 0
  have h₁ := ho 1 1
  have h₂ := ho 0 1
  simp only [if_true] at h₀ h₁
  rw [if_neg (by decide)] at h₂
  have hd : (m 0 0 * m 1 1 - m 0 1 * m 1 0) ^ 2 = 1 := by
    linear_combination (m 1 0 ^ 2 + m 1 1 ^ 2) * h₀ + h₁ -
      (m 0 0 * m 1 0 + m 0 1 * m 1 1) * h₂
  have hF : (1/2) * D.four p (f 0) (f 1) (P.B p θ) (P.L p θ) =
      (m 0 0 * m 1 1 - m 0 1 * m 1 0) * P.sigma o p θ := by
    change (1/2) * D.metric p (D.Rop p (f 0) (f 1) (P.L p θ)) (P.B p θ) = _
    rw [hx 0,hx 1]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs]
    norm_num [Bel.Null.J]
    ring
  have ha : |m 0 0 * m 1 1 - m 0 1 * m 1 0| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,hd,Real.sqrt_one]
  rw [hF,abs_mul,ha,one_mul]

end Screen

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

/-- The slab orientation, in which the adapted frames are positive. -/
def slabOrientation (B : Lapse.Data S Λ η) : B.product.Oriented where
  basis := referenceBasis B
  fibre p := (B.frame p).orientation
  local_positive p _ := by
    refine ⟨chartAt ChartSpace p.2,chart_mem_maximalAtlas p.2,mem_chart_source _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    refine ⟨mem_univ _,?_⟩
    refine Eq.trans ?_ (frame_orientation B ⟨hq.1,mem_univ _⟩)
    refine congrArg (fun b : Basis (Fin 3) ℝ ChartSpace =>
      (NormalFoliation.OrientedVolume.timeFirst b).orientation) ?_
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Atlas.coordinateBasis_apply,ContinuousLinearEquiv.symm_apply_eq]
    refine Eq.symm ?_
    change mfderiv 𝓘(ℝ,ChartSpace) 𝓘(ℝ,ChartSpace) (chartAt ChartSpace p.2) q.2 _ = _
    rw [show ⇑(chartAt ChartSpace p.2) = id from rfl,mfderiv_id]
    rfl

namespace Charts.Opposite

variable {C : Charts B K} {P : SpherePhase B.product} {θ : Sphere} (hC : C.Opposite P θ)
include hC

theorem slices_chi : C.Slices (fun q => two (P.jet q θ).chi) fun q => two (C.nullForm q) :=
  fun _ hq w => hC.chi hq (0,w 0) (0,w 1)

theorem slices_zeta : C.Slices (fun q => one (P.jet q θ).zeta) fun q => one (C.zeta q) :=
  fun _ hq w => hC.zeta hq (0,w 0)

theorem slices_kappa : C.Slices (fun q => one (P.jet q θ).kappa) fun q => one (C.kappa q) :=
  fun _ hq w => hC.kappa hq (0,w 0)

theorem slices_kappaBar : C.Slices (fun q => one (P.jet q θ).U) fun q => one (C.kappaBar q) :=
  fun _ hq w => hC.kappaBar hq (0,w 0)

theorem slices_eta : C.Slices (fun q => two (P.jet q θ).eta) fun q => two (B.product.k q) :=
  fun _ hq w => hC.eta hq (0,w 0) (0,w 1)

variable (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base} (hz : z ∈ domain s)

local notation "𝓗" => C.plane v hs

include hs hz

/-! ### First order fields -/

theorem size_chi : P.size (C.faceIn v z) θ (two (P.jet (C.faceIn v z) θ).chi) =
    (𝓗).length (C.shear v) z := by
  have h := hC.size_face v hs hz hC.slices_chi
  rw [C.shear_eq v]
  exact h

theorem size_zeta : P.size (C.faceIn v z) θ (one (P.jet (C.faceIn v z) θ).zeta) =
    (𝓗).length (C.torsion v) z := by
  have h := hC.size_face v hs hz hC.slices_zeta
  exact h

theorem size_kappa : P.size (C.faceIn v z) θ (one (P.jet (C.faceIn v z) θ).kappa) =
    (𝓗).length (C.energyField v 0) z := by
  have h := hC.size_face v hs hz hC.slices_kappa
  exact h

theorem size_kappaBar : P.size (C.faceIn v z) θ (one (P.jet (C.faceIn v z) θ).U) =
    (𝓗).length (C.energyField v 1) z := by
  have h := hC.size_face v hs hz hC.slices_kappaBar
  exact h

theorem size_eta : P.size (C.faceIn v z) θ (two (P.jet (C.faceIn v z) θ).eta) =
    (𝓗).length (C.energyField v 4) z := by
  have h := hC.size_face v hs hz hC.slices_eta
  exact h

theorem size_d : |(P.jet (C.faceIn v z) θ).d| = (𝓗).length (C.energyField v 2) z := by
  rw [hC.d (C.faceIn_maps v hs hz),← C.length_scalar v hs hz,C.onFace_eq]
  exact congrArg (fun F => (𝓗).length F z) (C.faceField_scalar v C.deltaMinus).symm

theorem size_nu : |(P.jet (C.faceIn v z) θ).nu| = (𝓗).length (C.energyField v 3) z := by
  rw [hC.nu (C.faceIn_maps v hs hz),← C.length_scalar v hs hz,C.onFace_eq]
  exact congrArg (fun F => (𝓗).length F z) (C.faceField_scalar v C.deltaPlus).symm

theorem size_nabla_chi :
    P.size (C.faceIn v z) θ (P.nabla θ (fun q => two (P.jet q θ).chi) (C.faceIn v z)) =
      (𝓗).length ((𝓗).gradient (C.shear v)) z := by
  have h := hC.size_nabla v hs hz (screen_tensor (chi_field P) (mem_univ θ))
    (two_smooth C.nullForm_smooth) hC.slices_chi
  rw [C.shear_eq v]
  exact h

theorem size_nabla_zeta :
    P.size (C.faceIn v z) θ (P.nabla θ (fun q => one (P.jet q θ).zeta) (C.faceIn v z)) =
      (𝓗).length ((𝓗).gradient (C.torsion v)) z := by
  have h := hC.size_nabla v hs hz (screen_tensor (zeta_field P) (mem_univ θ))
    (one_smooth C.zeta_smooth) hC.slices_zeta
  exact h

/-- The derivative `Bb` of the null lapse. -/
theorem size_incoming : |diff B.times (fun q => P.b q θ) (C.faceIn v z)
    (P.B (C.faceIn v z) θ)| = (𝓗).length (C.onFace v C.incomingLapse) z := by
  have hp := C.faceIn_maps v hs hz
  rw [C.length_scalar v hs hz,Charts.incomingLapse,hC.Lbar hp,diff_self]
  exact congrArg (fun L : ChartPoint →L[ℝ] ℝ => |L _|)
    (fderivWithin_congr (fun q hq => hC.b hq) (hC.b hp))

/-! ### Curvature -/

/-- The sizes of the null curvature components in the order `α, β, ρ, σ`. -/
theorem size_curvature : P.size (C.faceIn v z) θ (two (P.alpha (C.faceIn v z) θ)) =
      C.curvatureSizes v hs z 0 ∧
    P.size (C.faceIn v z) θ (one (P.beta (C.faceIn v z) θ)) = C.curvatureSizes v hs z 1 ∧
    |P.rho (C.faceIn v z) θ| = C.curvatureSizes v hs z 2 ∧
    |P.sigma (slabOrientation B) (C.faceIn v z) θ| = C.curvatureSizes v hs z 3 := by
  obtain ⟨b,hb,h₀,h₃,-⟩ := C.exists_frame v hs hz
  have hp := C.faceIn_maps v hs hz
  have hL := P.laws hp.1 (mem_univ θ)
  let f : Index → ChartPoint := fun i => dι (C.face v z) (axis b i)
  have hN : P.N (C.faceIn v z) θ = (0,V B C.U (C.faceIn v z)) := hC.N hp
  have hm (i j : Slot) : B.metric (C.faceIn v z) (dι (C.face v z) (b i)) (dι (C.face v z) (b j)) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
    have h := metric_apply (B := B) (C.face v z) (b i) (b j)
    rw [C.incl_face v hp.1] at h
    exact h.symm.trans (hb i j)
  have hf : P.ScreenPair (C.faceIn v z) θ f := by
    refine ⟨fun a => ?_,fun a c => ?_⟩
    · rw [P.plane_proj hp.1 (mem_univ θ)]
      refine Jet.Laws.proj_eq (j := P.jet (C.faceIn v z) θ) ?_ ?_
      · refine Eq.trans (congrArg (B.metric (C.faceIn v z) (f a)) h₀.symm)
          ((hm _ _).trans (if_neg ?_))
        fin_cases a <;> decide
      · refine Eq.trans (congrArg (B.metric (C.faceIn v z) (f a)) (hN.trans h₃.symm))
          ((hm _ _).trans (if_neg ?_))
        fin_cases a <;> decide
    · refine (hm _ _).trans ?_
      fin_cases a <;> fin_cases c <;> simp
  have hl : P.L (C.faceIn v z) θ = B.T (C.faceIn v z) + (0,V B C.U (C.faceIn v z)) := hC.L hp
  have hb' : P.B (C.faceIn v z) θ = B.T (C.faceIn v z) - (0,V B C.U (C.faceIn v z)) := hC.Lbar hp
  rw [C.curvatureSizes_slab v hs hz hb h₀ h₃]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf.size_two hp.1 (mem_univ θ)]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [P.alpha_apply,hf.fix hp.1 (mem_univ θ) i,hf.fix hp.1 (mem_univ θ) j,B.product_four,hl]
  · rw [hf.size_one hp.1 (mem_univ θ)]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [P.beta_apply,hf.fix hp.1 (mem_univ θ) i,B.product_four,hl,hb']
  · rw [PositivePhase.rho,B.product_four,hl,hb']
    rfl
  · rw [← sigma_size hp.1 (mem_univ θ) B.product_vacuum _ hf,B.product_four,hl,hb']
    rfl

end Charts.Opposite

end Curvature.Optical.FixedFace
